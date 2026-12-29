use purust_core::{PurustExceptionError, Value};
use rustc_hash::FxHashSet;
use std::sync::{Arc, Mutex, OnceLock};

static CREATED_DIRS: OnceLock<Mutex<FxHashSet<String>>> = OnceLock::new();

fn ensure_dir_cached(dir_s: &str) {
    let cache = CREATED_DIRS.get_or_init(|| Mutex::new(FxHashSet::default()));
    if cache.lock().unwrap().contains(dir_s) {
        return;
    }
    std::fs::create_dir_all(dir_s).expect("mkdirAll failed");
    cache.lock().unwrap().insert(dir_s.to_owned());
}

pub fn Purjs_Build_FileEmission_isMissingFile(err: Value) -> bool {
    let msg = if let Value::Class(ref payload) = *err.resolve() {
        if let Some(e) = payload.downcast_ref::<Arc<PurustExceptionError>>() {
            e.message.clone()
        } else if let Some(e) = payload.downcast_ref::<PurustExceptionError>() {
            e.message.clone()
        } else {
            String::new()
        }
    } else {
        String::new()
    };
    msg.contains("ENOENT")
        || msg.contains("No such file or directory")
        || msg.contains("no such file or directory")
}

pub fn Purjs_Build_FileEmission_mkdirAndWriteIfChanged(
    dir: purust_core::PursString,
    file_path: purust_core::PursString,
    contents: purust_core::PursString,
) -> Value {
    Value::Func1(purust_core::Func1::Shared(Arc::new(move |_| {
        let dir_s = purust_core::purust_string_to_utf8_cow(dir.as_str());
        let path_s = purust_core::purust_string_to_utf8_cow(file_path.as_str());
        let body_s = purust_core::purust_string_to_utf8_cow(contents.as_str());
        let next = body_s.as_bytes();
        match std::fs::metadata(path_s.as_ref()) {
            Ok(meta) => {
                if meta.is_file() && meta.len() == next.len() as u64 {
                    if let Ok(prev) = std::fs::read(path_s.as_ref()) {
                        if prev == next {
                            return Value::Unit;
                        }
                    }
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                ensure_dir_cached(dir_s.as_ref());
            }
            Err(e) => panic!("{e}"),
        }
        if let Err(e) = std::fs::write(path_s.as_ref(), next) {
            if e.kind() == std::io::ErrorKind::NotFound {
                std::fs::create_dir_all(dir_s.as_ref()).expect("mkdirAll failed");
                std::fs::write(path_s.as_ref(), next).expect("writeFile failed");
            } else {
                panic!("writeFile failed: {e}");
            }
        }
        Value::Unit
    })))
}

pub fn Purjs_Build_FileEmission_writeFileDirect(
    dir: purust_core::PursString,
    file_path: purust_core::PursString,
    contents: purust_core::PursString,
) -> Value {
    Value::Func1(purust_core::Func1::Shared(Arc::new(move |_| {
        let dir_s = purust_core::purust_string_to_utf8_cow(dir.as_str());
        let path_s = purust_core::purust_string_to_utf8_cow(file_path.as_str());
        let body_s = purust_core::purust_string_to_utf8_cow(contents.as_str());
        if let Err(e) = std::fs::create_dir(dir_s.as_ref()) {
            if e.kind() != std::io::ErrorKind::AlreadyExists {
                std::fs::create_dir_all(dir_s.as_ref()).expect("mkdirAll failed");
            }
        }
        std::fs::write(path_s.as_ref(), body_s.as_bytes()).expect("writeFile failed");
        Value::Unit
    })))
}

pub fn Purjs_Build_FileEmission_writeModuleFilesDirect(
    dir: purust_core::PursString,
    index_code: purust_core::PursString,
    has_foreign: bool,
    foreign_code: purust_core::PursString,
    has_map: bool,
    map_code: purust_core::PursString,
) -> Value {
    Value::Func1(purust_core::Func1::Shared(Arc::new(move |_| {
        let dir_s = purust_core::purust_string_to_utf8_cow(dir.as_str());
        if let Err(e) = std::fs::create_dir(dir_s.as_ref()) {
            if e.kind() != std::io::ErrorKind::AlreadyExists {
                std::fs::create_dir_all(dir_s.as_ref()).expect("mkdirAll failed");
            }
        }
        if has_foreign {
            let body = purust_core::purust_string_to_utf8_cow(foreign_code.as_str());
            let mut p = String::with_capacity(dir_s.len() + 11);
            p.push_str(dir_s.as_ref());
            p.push_str("/foreign.js");
            std::fs::write(&p, body.as_bytes()).expect("writeFile failed");
        }
        {
            let body = purust_core::purust_string_to_utf8_cow(index_code.as_str());
            let mut p = String::with_capacity(dir_s.len() + 9);
            p.push_str(dir_s.as_ref());
            p.push_str("/index.js");
            std::fs::write(&p, body.as_bytes()).expect("writeFile failed");
        }
        if has_map {
            let body = purust_core::purust_string_to_utf8_cow(map_code.as_str());
            let mut p = String::with_capacity(dir_s.len() + 13);
            p.push_str(dir_s.as_ref());
            p.push_str("/index.js.map");
            std::fs::write(&p, body.as_bytes()).expect("writeFile failed");
        }
        Value::Unit
    })))
}

pub fn Purjs_Build_FileEmission_removeFileIfExists(
    file_path: purust_core::PursString,
) -> Value {
    Value::Func1(purust_core::Func1::Shared(Arc::new(move |_| {
        let path_s = purust_core::purust_string_to_utf8_cow(file_path.as_str());
        if let Err(e) = std::fs::remove_file(path_s.as_ref()) {
            if e.kind() != std::io::ErrorKind::NotFound {
                panic!("removeFileIfExists failed: {e}");
            }
        }
        Value::Unit
    })))
}

pub fn Purjs_Build_FileEmission_pruneStaleModuleDir(dir: purust_core::PursString) -> Value {
    Value::Func1(purust_core::Func1::Shared(Arc::new(move |_| {
        let dir_s = purust_core::purust_string_to_utf8_cow(dir.as_str());
        if !std::path::Path::new(dir_s.as_ref()).is_dir() {
            if let Some(cache) = CREATED_DIRS.get() {
                cache.lock().unwrap().remove(dir_s.as_ref());
            }
            return Value::Unit;
        }
        for f in [
            "index.js",
            "index.js.map",
            "foreign.js",
            "main.mjs",
            "main.bundle.mjs",
        ] {
            let mut p = String::with_capacity(dir_s.len() + 1 + f.len());
            p.push_str(dir_s.as_ref());
            p.push('/');
            p.push_str(f);
            if let Err(e) = std::fs::remove_file(&p) {
                if e.kind() != std::io::ErrorKind::NotFound {
                    panic!("pruneStaleModuleDir remove_file failed: {e}");
                }
            }
        }
        let _ = std::fs::remove_dir(dir_s.as_ref());
        if let Some(cache) = CREATED_DIRS.get() {
            cache.lock().unwrap().remove(dir_s.as_ref());
        }
        Value::Unit
    })))
}
