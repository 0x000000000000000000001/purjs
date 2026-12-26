use purust_core::{Func1, Value};
use rustc_hash::FxHashSet;
use serde::{Deserialize, Serialize};
use std::cell::Cell;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{mpsc, Arc, Condvar, Mutex, OnceLock};
use std::time::UNIX_EPOCH;

pub struct ReadResult {
    pub error: String,
    pub ok: bool,
    pub value: String,
}

pub struct ReadFileItem {
    pub error: String,
    pub ok: bool,
    pub path: String,
    pub value: String,
}

pub struct WriteResult {
    pub error: String,
    pub ok: bool,
}

pub struct WriteOutputItem {
    pub json: String,
    pub modName: String,
}

pub struct WriteFileItem {
    pub content: String,
    pub path: String,
}

pub struct StatItem {
    pub exists: bool,
    pub mtimeNs: String,
    pub path: String,
    pub size: i64,
}

pub struct FastSpagoResult {
    pub censorWarnings: Vec<String>,
    pub files: Vec<String>,
    pub ok: bool,
    pub packageDirs: Vec<String>,
}

pub struct MuLock {
    mu: Mutex<()>,
}

struct FsJob {
    func: *const (dyn Fn(usize) + Sync),
    workers: usize,
    done_lock: *const Mutex<usize>,
    done_cv: *const Condvar,
    panic: *const Mutex<Option<Box<dyn std::any::Any + Send>>>,
}

unsafe impl Send for FsJob {}

struct FsPoolState {
    epoch: u64,
    job: Option<FsJob>,
}

struct FsWorkerPool {
    num_workers: usize,
    dispatch_lock: Mutex<()>,
    state: Arc<(Mutex<FsPoolState>, Condvar)>,
}

std::thread_local! {
    static IN_FS_POOL: Cell<bool> = const { Cell::new(false) };
}

static FS_POOL: OnceLock<FsWorkerPool> = OnceLock::new();

fn perf_core_count() -> usize {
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
            return val as usize;
        }
    }
    std::thread::available_parallelism()
        .map(|p| p.get())
        .unwrap_or(2)
}

impl FsWorkerPool {
    fn global() -> &'static Self {
        FS_POOL.get_or_init(|| {
            // Empirical optimum on macOS APFS: 4 threads minimizes VFS vnode lock contention
            // (faster wall time and 2.5x less kernel sys CPU than 8-10 threads).
            let num_workers = perf_core_count().clamp(2, 4);
            let state = Arc::new((
                Mutex::new(FsPoolState { epoch: 0, job: None }),
                Condvar::new(),
            ));
            for wid in 0..num_workers {
                let st = Arc::clone(&state);
                std::thread::Builder::new()
                    .name(format!("purjs-fs-{wid}"))
                    .stack_size(2 * 1024 * 1024)
                    .spawn(move || {
                        IN_FS_POOL.with(|c| c.set(true));
                        let mut seen_epoch = 0u64;
                        let (lock, cv) = &*st;
                        loop {
                            let job = {
                                let mut g = lock.lock().unwrap();
                                while g.epoch == seen_epoch {
                                    g = cv.wait(g).unwrap();
                                }
                                seen_epoch = g.epoch;
                                match g.job.as_ref() {
                                    Some(j) if wid < j.workers => Some(FsJob {
                                        func: j.func,
                                        workers: j.workers,
                                        done_lock: j.done_lock,
                                        done_cv: j.done_cv,
                                        panic: j.panic,
                                    }),
                                    _ => None,
                                }
                            };
                            if let Some(j) = job {
                                let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(
                                    || unsafe { (&*j.func)(wid) },
                                ));
                                if let Err(p) = res {
                                    let mut pg = unsafe { (&*j.panic).lock().unwrap() };
                                    if pg.is_none() {
                                        *pg = Some(p);
                                    }
                                }
                                let mut rem = unsafe { (&*j.done_lock).lock().unwrap() };
                                *rem -= 1;
                                if *rem == 0 {
                                    unsafe { (&*j.done_cv).notify_one() };
                                }
                            }
                        }
                    })
                    .expect("spawn purjs fs worker");
            }
            FsWorkerPool {
                num_workers,
                dispatch_lock: Mutex::new(()),
                state,
            }
        })
    }

    fn run<F: Fn(usize) + Sync>(&self, workers: usize, f: F) {
        let w = workers.min(self.num_workers);
        if w <= 1 {
            f(0);
            return;
        }
        if IN_FS_POOL.with(|c| c.get()) {
            std::thread::scope(|s| {
                for wid in 0..w {
                    let f_ref = &f;
                    s.spawn(move || f_ref(wid));
                }
            });
            return;
        }
        let _dispatch = self.dispatch_lock.lock().unwrap();
        let f_dyn: &(dyn Fn(usize) + Sync) = &f;
        let f_ptr: *const (dyn Fn(usize) + Sync) = unsafe { std::mem::transmute(f_dyn) };
        let done_lock = Mutex::new(w);
        let done_cv = Condvar::new();
        let panic_slot: Mutex<Option<Box<dyn std::any::Any + Send>>> = Mutex::new(None);
        {
            let (lock, cv) = &*self.state;
            let mut g = lock.lock().unwrap();
            g.job = Some(FsJob {
                func: f_ptr,
                workers: w,
                done_lock: &done_lock,
                done_cv: &done_cv,
                panic: &panic_slot,
            });
            g.epoch += 1;
            cv.notify_all();
        }
        {
            let mut rem = done_lock.lock().unwrap();
            while *rem > 0 {
                rem = done_cv.wait(rem).unwrap();
            }
        }
        {
            let (lock, _) = &*self.state;
            lock.lock().unwrap().job = None;
        }
        if let Some(p) = panic_slot.into_inner().unwrap() {
            std::panic::resume_unwind(p);
        }
    }
}

fn parallel_collect<T: Send, F: Fn(usize) -> T + Sync>(
    n: usize,
    seq_threshold: usize,
    f: F,
) -> Vec<T> {
    if n == 0 {
        return Vec::new();
    }
    if n <= seq_threshold {
        return (0..n).map(f).collect();
    }
    let pool = FsWorkerPool::global();
    let workers = pool.num_workers.min(n);
    let next = AtomicUsize::new(0);
    let buckets: Vec<Mutex<Vec<(usize, T)>>> = (0..workers)
        .map(|_| Mutex::new(Vec::with_capacity(n / workers + 8)))
        .collect();
    pool.run(workers, |wid| {
        let mut local = Vec::with_capacity(n / workers + 8);
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            if i >= n {
                break;
            }
            local.push((i, f(i)));
        }
        *buckets[wid].lock().unwrap() = local;
    });
    let mut slots: Vec<Option<T>> = (0..n).map(|_| None).collect();
    for b in buckets {
        for (i, val) in b.into_inner().unwrap() {
            slots[i] = Some(val);
        }
    }
    slots.into_iter().map(|s| s.unwrap()).collect()
}

fn parallel_for<F: Fn(usize) + Sync>(n: usize, seq_threshold: usize, f: F) {
    if n == 0 {
        return;
    }
    if n <= seq_threshold {
        for i in 0..n {
            f(i);
        }
        return;
    }
    let pool = FsWorkerPool::global();
    let workers = pool.num_workers.min(n);
    let next = AtomicUsize::new(0);
    pool.run(workers, |_wid| loop {
        let i = next.fetch_add(1, Ordering::Relaxed);
        if i >= n {
            return;
        }
        f(i);
    });
}

fn read_file_fast(path: &str) -> std::io::Result<String> {
    let mut f = std::fs::File::open(path)?;
    let len = f.metadata().map(|m| m.len() as usize).unwrap_or(0);
    if len > 0 {
        #[cfg(unix)]
        {
            use std::os::unix::io::AsRawFd;
            const PROT_READ: i32 = 1;
            const MAP_PRIVATE: i32 = 2;
            const MAP_FAILED: *mut std::ffi::c_void = !0usize as *mut std::ffi::c_void;
            unsafe extern "C" {
                fn mmap(
                    addr: *mut std::ffi::c_void,
                    length: usize,
                    prot: i32,
                    flags: i32,
                    fd: i32,
                    offset: i64,
                ) -> *mut std::ffi::c_void;
                fn munmap(addr: *mut std::ffi::c_void, length: usize) -> i32;
            }
            let ptr = unsafe {
                mmap(
                    std::ptr::null_mut(),
                    len,
                    PROT_READ,
                    MAP_PRIVATE,
                    f.as_raw_fd(),
                    0,
                )
            };
            if ptr != MAP_FAILED {
                let slice = unsafe { std::slice::from_raw_parts(ptr as *const u8, len) };
                let res = std::str::from_utf8(slice)
                    .map(|s| s.to_owned())
                    .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e));
                unsafe {
                    munmap(ptr, len);
                }
                return res;
            }
        }
        let mut buf = vec![0u8; len];
        if f.read_exact(&mut buf).is_ok() {
            return String::from_utf8(buf)
                .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e));
        }
        let mut f2 = std::fs::File::open(path)?;
        let mut s = String::new();
        f2.read_to_string(&mut s)?;
        return Ok(s);
    }
    let mut s = String::new();
    f.read_to_string(&mut s)?;
    Ok(s)
}

pub fn readTextFile(path: &str) -> ReadResult {
    match read_file_fast(path) {
        Ok(value) => ReadResult { ok: true, value, error: String::new() },
        Err(e) => ReadResult { ok: false, value: String::new(), error: e.to_string() },
    }
}

pub fn readTextFilesPar(paths: &[String]) -> Vec<ReadFileItem> {
    parallel_collect(paths.len(), 4, |i| {
        let p = &paths[i];
        match read_file_fast(p) {
            Ok(value) => ReadFileItem { path: p.clone(), ok: true, value, error: String::new() },
            Err(e) => ReadFileItem { path: p.clone(), ok: false, value: String::new(), error: e.to_string() },
        }
    })
}

pub fn writeTextFile(path: &str, content: &str) -> WriteResult {
    match std::fs::write(path, content) {
        Ok(()) => WriteResult { ok: true, error: String::new() },
        Err(e) => WriteResult { ok: false, error: e.to_string() },
    }
}

pub fn statFilesPar(paths: &[String]) -> Vec<StatItem> {
    parallel_collect(paths.len(), 8, |i| {
        let p = &paths[i];
        match std::fs::metadata(p) {
            Ok(info) => {
                let mtime_ns = info
                    .modified()
                    .ok()
                    .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
                    .map(|d| d.as_nanos().to_string())
                    .unwrap_or_default();
                StatItem {
                    path: p.clone(),
                    exists: true,
                    mtimeNs: mtime_ns,
                    size: info.len() as i64,
                }
            }
            Err(_) => StatItem {
                path: p.clone(),
                exists: false,
                mtimeNs: String::new(),
                size: 0,
            },
        }
    })
}

pub fn writeFilesPar(items: &[WriteFileItem]) -> WriteResult {
    let n = items.len();
    if n == 0 {
        return WriteResult { ok: true, error: String::new() };
    }
    let mut dirs = FxHashSet::default();
    for it in items {
        if let Some(d) = Path::new(&it.path).parent() {
            if dirs.insert(d.to_path_buf()) {
                if let Err(e) = std::fs::create_dir_all(d) {
                    return WriteResult {
                        ok: false,
                        error: format!("mu: failed to create {}: {e}", d.display()),
                    };
                }
            }
        }
    }
    let errs: Vec<Mutex<Option<String>>> = (0..n).map(|_| Mutex::new(None)).collect();
    parallel_for(n, 4, |i| {
        let it = &items[i];
        if let Err(e) = std::fs::write(&it.path, &it.content) {
            *errs[i].lock().unwrap() = Some(format!("mu: failed to write {}: {e}", it.path));
        }
    });
    for e in errs {
        if let Some(msg) = e.into_inner().unwrap() {
            return WriteResult { ok: false, error: msg };
        }
    }
    WriteResult { ok: true, error: String::new() }
}

pub fn writeOutputsPar(
    output_dir: &str,
    compact_stderr: bool,
    items: &[WriteOutputItem],
) -> WriteResult {
    let n = items.len();
    if n == 0 {
        return WriteResult { ok: true, error: String::new() };
    }
    if let Err(e) = std::fs::create_dir_all(output_dir) {
        return WriteResult {
            ok: false,
            error: format!("mu: failed to create {output_dir}: {e}"),
        };
    }
    let errs: Vec<Mutex<Option<String>>> = (0..n).map(|_| Mutex::new(None)).collect();
    parallel_for(n, 1, |i| {
        let it = &items[i];
        let mod_dir = format!("{output_dir}/{}", it.modName);
        if let Err(e) = std::fs::create_dir_all(&mod_dir) {
            *errs[i].lock().unwrap() = Some(format!("mu: failed to create {mod_dir}: {e}"));
            return;
        }
        let out_path = format!("{mod_dir}/corefn.json");
        if let Err(e) = std::fs::write(&out_path, &it.json) {
            *errs[i].lock().unwrap() = Some(format!("mu: failed to write {out_path}: {e}"));
        }
    });
    for e in errs {
        if let Some(msg) = e.into_inner().unwrap() {
            return WriteResult { ok: false, error: msg };
        }
    }
    let names: Vec<String> = items.iter().map(|it| it.modName.clone()).collect();
    printCompiledSummary(output_dir, compact_stderr, &names);
    WriteResult { ok: true, error: String::new() }
}

pub fn mkdirAll(path: &str) -> WriteResult {
    match std::fs::create_dir_all(path) {
        Ok(()) => WriteResult { ok: true, error: String::new() },
        Err(e) => WriteResult { ok: false, error: e.to_string() },
    }
}

pub fn fileExists(path: &str) -> bool {
    std::fs::metadata(path).is_ok()
}

pub fn hasCorefnOutput(output_dir: &str) -> bool {
    if Path::new(output_dir).join(".mu-cache").exists() {
        return false;
    }
    let Ok(rd) = std::fs::read_dir(output_dir) else { return false; };
    for ent in rd.filter_map(Result::ok) {
        if !ent.file_type().map(|t| t.is_dir()).unwrap_or(false) {
            continue;
        }
        if ent.file_name().to_string_lossy().starts_with('.') {
            continue;
        }
        let p = ent.path().join("corefn.json");
        if let Ok(data) = std::fs::read(&p) {
            if let Ok(v) = serde_json::from_slice::<serde_json::Value>(&data) {
                if v.get("dataDecls").is_some_and(|x| x.is_array())
                    || v.get("classDecls").is_some_and(|x| x.is_array())
                    || v.get("typeTable").is_some_and(|x| x.is_array())
                {
                    return true;
                }
            }
        }
    }
    false
}

pub fn printLine(message: &str) {
    println!("{message}");
}

pub fn printErrLine(message: &str) {
    eprintln!("{message}");
}

pub fn printCompiledSummary(output_dir: &str, compact_stderr: bool, mod_names: &[String]) {
    let n = mod_names.len();
    if n == 0 {
        return;
    }
    if compact_stderr {
        let mut out = std::io::BufWriter::new(std::io::stderr().lock());
        for (i, m) in mod_names.iter().enumerate() {
            let _ = writeln!(out, "[{} of {}] Compiling {}", i + 1, n, m);
        }
        let _ = out.flush();
    } else {
        let mut out = std::io::BufWriter::new(std::io::stdout().lock());
        for m in mod_names {
            let _ = writeln!(out, "mu: compiled {} -> {}/{}/corefn.json", m, output_dir, m);
        }
        let _ = out.flush();
    }
}

struct AsyncWriter {
    tx: Option<mpsc::SyncSender<(String, String)>>,
    handles: Vec<std::thread::JoinHandle<()>>,
    err: Arc<Mutex<Option<String>>>,
}

static ASYNC_WRITER: Mutex<Option<(String, AsyncWriter)>> = Mutex::new(None);

fn write_output_sync(output_dir: &str, mod_name: &str, json_str: &str) -> String {
    let mod_dir = format!("{output_dir}/{mod_name}");
    if let Err(e) = std::fs::create_dir(&mod_dir) {
        if e.kind() != std::io::ErrorKind::AlreadyExists {
            if let Err(e2) = std::fs::create_dir_all(&mod_dir) {
                return format!("mu: failed to create {mod_dir}: {e2}");
            }
        }
    }
    let out_path = format!("{mod_dir}/corefn.json");
    match std::fs::write(&out_path, json_str) {
        Ok(()) => String::new(),
        Err(e) => format!("mu: failed to write {out_path}: {e}"),
    }
}

fn close_writer(mut w: AsyncWriter) -> Option<String> {
    drop(w.tx.take());
    for h in w.handles.drain(..) {
        let _ = h.join();
    }
    w.err.lock().unwrap().clone()
}

pub fn startAsyncOutputWriter(output_dir: &str) -> i64 {
    if let Some((_, prev)) = ASYNC_WRITER.lock().unwrap().take() {
        let _ = close_writer(prev);
    }
    let err_slot = Arc::new(Mutex::new(None));
    if let Err(e) = std::fs::create_dir_all(output_dir) {
        *err_slot.lock().unwrap() = Some(format!("mu: failed to create {output_dir}: {e}"));
    }
    let (tx, rx) = mpsc::sync_channel::<(String, String)>(256);
    let rx = Arc::new(Mutex::new(rx));
    let mut handles = Vec::with_capacity(8);
    for _ in 0..8 {
        let rx_c = rx.clone();
        let dir_c = output_dir.to_owned();
        let err_c = err_slot.clone();
        handles.push(std::thread::spawn(move || loop {
            let job = { rx_c.lock().unwrap().recv() };
            let Ok((m, j)) = job else { return; };
            let e = write_output_sync(&dir_c, &m, &j);
            if !e.is_empty() {
                let mut g = err_c.lock().unwrap();
                if g.is_none() {
                    *g = Some(e);
                }
            }
        }));
    }
    *ASYNC_WRITER.lock().unwrap() = Some((
        output_dir.to_owned(),
        AsyncWriter {
            tx: Some(tx),
            handles,
            err: err_slot,
        },
    ));
    1
}

pub fn enqueueOutputFile(_h: i64, mod_name: &str, json_str: &str) -> String {
    let tx_and_dir = {
        let g = ASYNC_WRITER.lock().unwrap();
        g.as_ref().map(|(d, w)| (d.clone(), w.tx.clone()))
    };
    if let Some((dir, Some(tx))) = tx_and_dir {
        if tx.send((mod_name.to_owned(), json_str.to_owned())).is_ok() {
            return String::new();
        }
        return write_output_sync(&dir, mod_name, json_str);
    }
    String::new()
}

pub fn flushAsyncOutputWriter(_x: Value) -> WriteResult {
    let prev = ASYNC_WRITER.lock().unwrap().take();
    if let Some((_, w)) = prev {
        if let Some(err) = close_writer(w) {
            return WriteResult { ok: false, error: err };
        }
    }
    WriteResult { ok: true, error: String::new() }
}

enum SuffixMatcher<'a> {
    Any,
    EndsWith(&'a str),
    BaseGlob(Option<glob::Pattern>),
    RelGlob(Option<glob::Pattern>),
}

fn expand_double_star_vec(pat: &str, idx: usize) -> Vec<String> {
    let raw_prefix = &pat[..idx];
    let prefix = raw_prefix.trim_end_matches('/');
    let prefix = if prefix.is_empty() {
        if raw_prefix.starts_with('/') { "/" } else { "." }
    } else {
        prefix
    };
    let root_path = Path::new(prefix);
    let suffix = pat[idx + 2..].trim_start_matches('/');
    let has_slash = suffix.contains('/');
    let matcher = if suffix.is_empty() {
        SuffixMatcher::Any
    } else if !has_slash && suffix.starts_with('*') && !suffix[1..].contains(['*', '?', '[']) {
        SuffixMatcher::EndsWith(&suffix[1..])
    } else if !has_slash {
        SuffixMatcher::BaseGlob(glob::Pattern::new(suffix).ok())
    } else {
        SuffixMatcher::RelGlob(glob::Pattern::new(suffix).ok())
    };
    let mut visited: Option<FxHashSet<PathBuf>> = None;
    let mut matched = Vec::new();
    fn walk(
        root: &Path,
        dir: &Path,
        matcher: &SuffixMatcher<'_>,
        visited: &mut Option<FxHashSet<PathBuf>>,
        matched: &mut Vec<String>,
    ) {
        let Ok(rd) = std::fs::read_dir(dir) else { return; };
        for ent in rd.filter_map(Result::ok) {
            let full = ent.path();
            let Ok(ft) = ent.file_type() else { continue; };
            if ft.is_dir() {
                walk(root, &full, matcher, visited, matched);
                continue;
            }
            if ft.is_symlink() {
                let Ok(meta) = std::fs::metadata(&full) else { continue; };
                if meta.is_dir() {
                    let set = visited.get_or_insert_with(|| {
                        let mut s = FxHashSet::default();
                        if let Ok(rr) = std::fs::canonicalize(root) {
                            s.insert(rr);
                        }
                        s
                    });
                    if let Ok(real_dir) = std::fs::canonicalize(&full) {
                        if set.insert(real_dir) {
                            walk(root, &full, matcher, visited, matched);
                        }
                    }
                    continue;
                }
                if !meta.is_file() {
                    continue;
                }
            }
            let ok = match matcher {
                SuffixMatcher::Any => true,
                SuffixMatcher::EndsWith(ext) => {
                    ent.file_name().to_str().is_some_and(|b| b.ends_with(ext))
                }
                SuffixMatcher::BaseGlob(Some(gp)) => {
                    gp.matches(&ent.file_name().to_string_lossy())
                }
                SuffixMatcher::BaseGlob(None) | SuffixMatcher::RelGlob(None) => false,
                SuffixMatcher::RelGlob(Some(gp)) => {
                    let rel = full.strip_prefix(root).unwrap_or(&full);
                    let rel_s = rel.to_string_lossy().replace('\\', "/");
                    gp.matches(&rel_s)
                        || rel_s.match_indices('/').any(|(i, _)| gp.matches(&rel_s[i + 1..]))
                }
            };
            if ok {
                matched.push(full.to_string_lossy().into_owned());
            }
        }
    }
    walk(root_path, root_path, &matcher, &mut visited, &mut matched);
    matched.sort();
    matched
}

fn expand_single_glob(pat: &str) -> Vec<String> {
    if !pat.contains(['*', '?', '[']) {
        return vec![pat.to_owned()];
    }
    if let Some(idx) = pat.find("**") {
        return expand_double_star_vec(pat, idx);
    }
    if let Ok(paths) = glob::glob(pat) {
        let mut ms: Vec<String> = paths
            .filter_map(Result::ok)
            .map(|p| p.to_string_lossy().into_owned())
            .collect();
        ms.sort();
        return ms;
    }
    Vec::new()
}

pub fn expandGlobs(patterns: &[String]) -> Vec<String> {
    let per_pat = parallel_collect(patterns.len(), 2, |i| expand_single_glob(&patterns[i]));
    let total: usize = per_pat.iter().map(Vec::len).sum();
    let mut seen = FxHashSet::with_capacity_and_hasher(total, Default::default());
    let mut out = Vec::with_capacity(total);
    for batch in per_pat {
        for p in batch {
            if seen.insert(p.clone()) {
                out.push(p);
            }
        }
    }
    out
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct FastSpagoDisk {
    schema: i64,
    scope_key: String,
    include_tests: bool,
    package_name: String,
    yaml_stamp: String,
    lock_stamp: String,
    package_dirs: Vec<String>,
    censor_warnings: Vec<String>,
    files: Vec<String>,
}

fn file_stamp_token(p: &str) -> String {
    match std::fs::metadata(p) {
        Ok(m) if m.is_file() => {
            let mt = m
                .modified()
                .ok()
                .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
                .map(|d| d.as_nanos())
                .unwrap_or(0);
            format!("{}:{}", m.len(), mt)
        }
        _ => String::new(),
    }
}

pub fn tryFastSpagoScope(
    cache_path: &str,
    scope_path: &str,
    scope_key: &str,
    spago_yaml: &str,
    spago_lock: &str,
    include_tests: bool,
    pkg_name: &str,
) -> FastSpagoResult {
    let empty = FastSpagoResult {
        censorWarnings: Vec::new(),
        files: Vec::new(),
        ok: false,
        packageDirs: Vec::new(),
    };
    if scope_key.is_empty() {
        return empty;
    }
    if std::fs::read_to_string(scope_path).ok().as_deref() != Some(scope_key) {
        return empty;
    }
    let Ok(raw) = std::fs::read(cache_path) else { return empty; };
    let Ok(disk) = serde_json::from_slice::<FastSpagoDisk>(&raw) else { return empty; };
    if disk.schema != 1
        || disk.scope_key != scope_key
        || disk.include_tests != include_tests
        || disk.package_name != pkg_name
        || disk.files.is_empty()
    {
        return empty;
    }
    let y = file_stamp_token(spago_yaml);
    let l = file_stamp_token(spago_lock);
    if y.is_empty() || l.is_empty() || y != disk.yaml_stamp || l != disk.lock_stamp {
        return empty;
    }
    FastSpagoResult {
        censorWarnings: disk.censor_warnings,
        files: disk.files,
        ok: true,
        packageDirs: disk.package_dirs,
    }
}

pub fn saveFastSpagoScope(
    cache_path: &str,
    scope_key: &str,
    spago_yaml: &str,
    spago_lock: &str,
    include_tests: bool,
    pkg_name: &str,
    package_dirs: Vec<String>,
    censor_warnings: Vec<String>,
    files: Vec<String>,
) -> WriteResult {
    if scope_key.is_empty() || files.is_empty() {
        return WriteResult { ok: true, error: String::new() };
    }
    let y = file_stamp_token(spago_yaml);
    let l = file_stamp_token(spago_lock);
    if y.is_empty() || l.is_empty() {
        return WriteResult { ok: true, error: String::new() };
    }
    let disk = FastSpagoDisk {
        schema: 1,
        scope_key: scope_key.to_owned(),
        include_tests,
        package_name: pkg_name.to_owned(),
        yaml_stamp: y,
        lock_stamp: l,
        package_dirs,
        censor_warnings,
        files,
    };
    let raw = match serde_json::to_vec(&disk) {
        Ok(b) => b,
        Err(e) => return WriteResult { ok: false, error: e.to_string() },
    };
    if let Some(d) = Path::new(cache_path).parent() {
        let _ = std::fs::create_dir_all(d);
    }
    match std::fs::write(cache_path, raw) {
        Ok(()) => WriteResult { ok: true, error: String::new() },
        Err(e) => WriteResult { ok: false, error: e.to_string() },
    }
}

pub fn newMuLock() -> MuLock {
    MuLock { mu: Mutex::new(()) }
}

pub fn withMuLockImpl(l: &MuLock, action: Func1<(), Value>) -> Value {
    let _g = l.mu.lock().unwrap();
    action(()).call_effect_ref()
}
