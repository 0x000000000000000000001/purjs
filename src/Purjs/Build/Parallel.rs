use purust_core::{Func1, PurustExceptionError, Value};
use rustc_hash::FxHashMap;
use std::any::Any;
use std::cell::Cell;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock};

enum PoolResult {
    Ok(Value),
    PursErr(Arc<PurustExceptionError>),
    Panic(Arc<String>),
}

fn payload_to_result(payload: Box<dyn Any + Send>) -> PoolResult {
    match payload.downcast::<Arc<PurustExceptionError>>() {
        Ok(err) => PoolResult::PursErr(*err),
        Err(other) => {
            let msg = if let Some(s) = other.downcast_ref::<&'static str>() {
                (*s).to_string()
            } else if let Some(s) = other.downcast_ref::<String>() {
                s.clone()
            } else {
                "worker thread panicked".to_string()
            };
            PoolResult::Panic(Arc::new(msg))
        }
    }
}

fn raise_result(res: PoolResult) -> Value {
    match res {
        PoolResult::Ok(v) => v,
        PoolResult::PursErr(err) => std::panic::resume_unwind(Box::new(err)),
        PoolResult::Panic(msg) => std::panic::resume_unwind(Box::new((*msg).clone())),
    }
}

type Task = Box<dyn FnOnce() + Send + 'static>;

struct GlobalPool {
    num_workers: usize,
    queue: Arc<(Mutex<(VecDeque<Task>, VecDeque<Task>)>, Condvar)>,
}

std::thread_local! {
    static IN_GLOBAL_POOL: Cell<bool> = const { Cell::new(false) };
}

static GLOBAL_POOL: OnceLock<GlobalPool> = OnceLock::new();

impl GlobalPool {
    fn global() -> &'static Self {
        GLOBAL_POOL.get_or_init(|| {
            let num_workers = (defaultJobs().clamp(1, 16)) as usize;
            let queue: Arc<(Mutex<(VecDeque<Task>, VecDeque<Task>)>, Condvar)> = Arc::new((
                Mutex::new((VecDeque::with_capacity(256), VecDeque::with_capacity(256))),
                Condvar::new(),
            ));
            for wid in 0..num_workers {
                let q = queue.clone();
                let _ = std::thread::Builder::new()
                    .name(format!("purjs-w-{wid}"))
                    .stack_size(32 * 1024 * 1024)
                    .spawn(move || {
                        IN_GLOBAL_POOL.with(|c| c.set(true));
                        loop {
                            let task = {
                                let (lock, cvar) = &*q;
                                let mut guard = lock.lock().unwrap();
                                while guard.0.is_empty() && guard.1.is_empty() {
                                    guard = cvar.wait(guard).unwrap();
                                }
                                guard.0.pop_front().or_else(|| guard.1.pop_front()).unwrap()
                            };
                            task();
                        }
                    });
            }
            GlobalPool { num_workers, queue }
        })
    }

    pub fn push_high(&self, t: Task) {
        let (lock, cvar) = &*self.queue;
        lock.lock().unwrap().0.push_back(t);
        cvar.notify_one();
    }

    pub fn push(&self, t: Task) {
        let (lock, cvar) = &*self.queue;
        lock.lock().unwrap().1.push_back(t);
        cvar.notify_one();
    }
}

struct EmitPool {
    queue: Arc<(Mutex<VecDeque<Task>>, Condvar)>,
}

static EMIT_POOL: OnceLock<EmitPool> = OnceLock::new();

impl EmitPool {
    fn global(requested: usize) -> &'static Self {
        EMIT_POOL.get_or_init(|| {
            let num_workers = requested.clamp(1, 8);
            let queue: Arc<(Mutex<VecDeque<Task>>, Condvar)> =
                Arc::new((Mutex::new(VecDeque::with_capacity(256)), Condvar::new()));
            for wid in 0..num_workers {
                let q = queue.clone();
                let _ = std::thread::Builder::new()
                    .name(format!("purjs-emit-{wid}"))
                    .stack_size(16 * 1024 * 1024)
                    .spawn(move || loop {
                        let task = {
                            let (lock, cvar) = &*q;
                            let mut guard = lock.lock().unwrap();
                            while guard.is_empty() {
                                guard = cvar.wait(guard).unwrap();
                            }
                            guard.pop_front().unwrap()
                        };
                        task();
                    });
            }
            EmitPool { queue }
        })
    }

    fn push(&self, t: Task) {
        let (lock, cvar) = &*self.queue;
        lock.lock().unwrap().push_back(t);
        cvar.notify_one();
    }
}

pub struct AsyncQueue {
    pool: &'static EmitPool,
    pending: Arc<(Mutex<usize>, Condvar)>,
    first_err: Arc<Mutex<Option<PoolResult>>>,
}

pub fn newAsyncQueue(workers: i64) -> AsyncQueue {
    AsyncQueue {
        pool: EmitPool::global(workers.max(1) as usize),
        pending: Arc::new((Mutex::new(0), Condvar::new())),
        first_err: Arc::new(Mutex::new(None)),
    }
}

pub fn enqueueAsync(q: &AsyncQueue, action: Value) {
    {
        let (lock, _) = &*q.pending;
        *lock.lock().unwrap() += 1;
    }
    let pending = q.pending.clone();
    let first_err = q.first_err.clone();
    q.pool.push(Box::new(move || {
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = action.call_effect_ref();
        }));
        if let Err(payload) = res {
            let mut eg = first_err.lock().unwrap();
            if eg.is_none() {
                *eg = Some(payload_to_result(payload));
            }
        }
        let (lock, cvar) = &*pending;
        let mut g = lock.lock().unwrap();
        *g -= 1;
        if *g == 0 {
            cvar.notify_all();
        }
    }));
}

pub fn awaitAsyncQueue(q: &AsyncQueue) {
    {
        let (lock, cvar) = &*q.pending;
        let mut g = lock.lock().unwrap();
        while *g > 0 {
            g = cvar.wait(g).unwrap();
        }
    }
    if let Some(err) = q.first_err.lock().unwrap().take() {
        raise_result(err);
    }
}

pub struct JobPool {
    results: Arc<(Mutex<VecDeque<PoolResult>>, Condvar)>,
}

pub struct AnyFuture {
    thunk: Mutex<Option<Func1<(), Value>>>,
    state: (Mutex<Option<PoolResult>>, Condvar),
}

impl AnyFuture {
    fn run_if_pending(&self) {
        let maybe_thunk = self.thunk.lock().unwrap().take();
        if let Some(thunk) = maybe_thunk {
            let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let eff = thunk(());
                eff.call_effect_ref()
            }));
            let out = match res {
                Ok(v) => PoolResult::Ok(v),
                Err(payload) => payload_to_result(payload),
            };
            let (lock, cvar) = &self.state;
            *lock.lock().unwrap() = Some(out);
            cvar.notify_all();
        }
    }
}

pub struct AnyFutureMap {
    items: Mutex<FxHashMap<i64, Arc<AnyFuture>>>,
}

fn perf_core_count() -> i64 {
    #[cfg(target_os = "macos")]
    {
        unsafe extern "C" {
            fn sysctlbyname(
                name: *const i8,
                oldp: *mut std::ffi::c_void,
                oldlenp: *mut usize,
                newp: *const std::ffi::c_void,
                newlen: usize,
            ) -> i32;
        }
        let mut val: u32 = 0;
        let mut len = std::mem::size_of::<u32>();
        let rc = unsafe {
            sysctlbyname(
                b"hw.perflevel0.physicalcpu\0".as_ptr() as *const i8,
                (&mut val as *mut u32).cast(),
                &mut len,
                std::ptr::null(),
                0,
            )
        };
        if rc == 0 && val > 0 {
            return val as i64;
        }
    }
    std::thread::available_parallelism()
        .map(|p| p.get() as i64)
        .unwrap_or(1)
}

pub fn defaultJobs() -> i64 {
    if let Ok(raw) = std::env::var("PURJS_JOBS") {
        if let Ok(n) = raw.parse::<i64>() {
            if (1..=32).contains(&n) {
                return n;
            }
        }
    }
    perf_core_count().clamp(1, 16)
}

pub fn newJobPool(jobs: i64) -> JobPool {
    let workers = jobs.max(1) as usize;
    let _ = GlobalPool::global();
    JobPool {
        results: Arc::new((
            Mutex::new(VecDeque::with_capacity(workers * 4 + 16)),
            Condvar::new(),
        )),
    }
}

pub fn forkRaw(pool: &JobPool, action: Value) {
    let results = pool.results.clone();
    GlobalPool::global().push_high(Box::new(move || {
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = action.call_effect_ref();
        }));
        if let Err(payload) = res {
            let (lock, cvar) = &*results;
            lock.lock().unwrap().push_back(payload_to_result(payload));
            cvar.notify_one();
        }
    }));
}

pub fn completeJobImpl(pool: &JobPool, val: Value) {
    let (lock, cvar) = &*pool.results;
    lock.lock().unwrap().push_back(PoolResult::Ok(val));
    cvar.notify_one();
}

pub fn failJob(pool: &JobPool, msg: &str) {
    let (lock, cvar) = &*pool.results;
    lock.lock()
        .unwrap()
        .push_back(PoolResult::PursErr(Arc::new(PurustExceptionError::new(msg))));
    cvar.notify_one();
}

pub fn awaitJobImpl(pool: &JobPool) -> Value {
    let (lock, cvar) = &*pool.results;
    let mut guard = lock.lock().unwrap();
    while guard.is_empty() {
        guard = cvar.wait(guard).unwrap();
    }
    raise_result(guard.pop_front().unwrap())
}

fn spawn_future_arc(thunk: Func1<(), Value>) -> Arc<AnyFuture> {
    let fut = Arc::new(AnyFuture {
        thunk: Mutex::new(Some(thunk)),
        state: (Mutex::new(None), Condvar::new()),
    });
    let fut_w = fut.clone();
    GlobalPool::global().push(Box::new(move || {
        fut_w.run_if_pending();
    }));
    fut
}

pub fn spawnFutureImpl(_pool: &JobPool, thunk: Func1<(), Value>) -> Arc<AnyFuture> {
    spawn_future_arc(thunk)
}

pub fn resolvedFutureImpl(val: Value) -> Arc<AnyFuture> {
    Arc::new(AnyFuture {
        thunk: Mutex::new(None),
        state: (Mutex::new(Some(PoolResult::Ok(val))), Condvar::new()),
    })
}

pub fn awaitFutureImpl(fut: &AnyFuture) -> Value {
    // If this future has not been claimed by any pool worker yet, run it
    // directly on the waiting thread (guarantees deadlock freedom for any DAG
    // of futures sharing GlobalPool, regardless of queue depth).
    fut.run_if_pending();
    let (lock, cvar) = &fut.state;
    let mut guard = lock.lock().unwrap();
    while guard.is_none() {
        guard = cvar.wait(guard).unwrap();
    }
    match guard.as_ref().unwrap() {
        PoolResult::Ok(v) => v.clone(),
        PoolResult::PursErr(err) => {
            let cloned = err.clone();
            drop(guard);
            std::panic::resume_unwind(Box::new(cloned));
        }
        PoolResult::Panic(msg) => {
            let cloned = (*msg).clone();
            drop(guard);
            std::panic::resume_unwind(Box::new(cloned));
        }
    }
}

pub fn newFutureMapImpl() -> AnyFutureMap {
    AnyFutureMap {
        items: Mutex::new(FxHashMap::with_capacity_and_hasher(64, Default::default())),
    }
}

pub fn putFutureImpl(m: &AnyFutureMap, key: i64, fut: Arc<AnyFuture>) {
    m.items.lock().unwrap().insert(key, fut);
}

pub fn takeOrSpawnFutureImpl(
    _pool: &JobPool,
    m: &AnyFutureMap,
    key: i64,
    thunk: Func1<(), Value>,
) -> Arc<AnyFuture> {
    if let Some(fut) = m.items.lock().unwrap().remove(&key) {
        return fut;
    }
    spawn_future_arc(thunk)
}

pub fn parMapEffectImpl(jobs: i64, f: Func1<Value, Value>, xs: &[Value]) -> Vec<Value> {
    let n = xs.len();
    if n == 0 {
        return Vec::new();
    }
    if n == 1 || jobs <= 1 || IN_GLOBAL_POOL.with(|c| c.get()) {
        return xs.iter().map(|x| f(x.clone()).call_effect_ref()).collect();
    }
    let pool = GlobalPool::global();
    let workers = (jobs as usize).min(n).min(pool.num_workers + 1);
    let helper_count = workers.saturating_sub(1);

    struct Batch {
        xs: Vec<Value>,
        f: Func1<Value, Value>,
        next: AtomicUsize,
        out: Vec<Mutex<Option<Value>>>,
        first_err: Mutex<Option<PoolResult>>,
        remaining: Mutex<usize>,
        done_cv: Condvar,
    }

    let batch = Arc::new(Batch {
        xs: xs.to_vec(),
        f,
        next: AtomicUsize::new(0),
        out: (0..n).map(|_| Mutex::new(None)).collect(),
        first_err: Mutex::new(None),
        remaining: Mutex::new(helper_count),
        done_cv: Condvar::new(),
    });

    fn run_worker(b: &Batch) {
        let n = b.xs.len();
        loop {
            let i = b.next.fetch_add(1, Ordering::Relaxed);
            if i >= n {
                return;
            }
            if b.first_err.lock().unwrap().is_some() {
                return;
            }
            let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                (b.f)(b.xs[i].clone()).call_effect_ref()
            }));
            match res {
                Ok(v) => *b.out[i].lock().unwrap() = Some(v),
                Err(payload) => {
                    let mut g = b.first_err.lock().unwrap();
                    if g.is_none() {
                        *g = Some(payload_to_result(payload));
                    }
                    return;
                }
            }
        }
    }

    for _ in 0..helper_count {
        let b = batch.clone();
        pool.push(Box::new(move || {
            run_worker(&b);
            let mut rem = b.remaining.lock().unwrap();
            *rem -= 1;
            if *rem == 0 {
                b.done_cv.notify_one();
            }
        }));
    }

    run_worker(&batch);

    {
        let mut rem = batch.remaining.lock().unwrap();
        while *rem > 0 {
            rem = batch.done_cv.wait(rem).unwrap();
        }
    }

    if let Some(err) = batch.first_err.lock().unwrap().take() {
        raise_result(err);
    }
    batch
        .out
        .iter()
        .map(|slot| slot.lock().unwrap().take().unwrap_or(Value::Unit))
        .collect()
}
