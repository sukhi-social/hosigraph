//! The door for a host that embeds the khana (C, or Haskell through its FFI).  The functions have the names and
//! shapes of khana-rkt's host (khana-rkt/embed/khana_host.h), so hosigraph's Hosigraph.Internal.Khana.Racket
//! links against this library instead without a change:
//!
//!   khana-open-file (path, schema, ids, readers) -> [:ok handle]
//!   khana-op        (handle, request)            -> [:ok value] | [:error "…"]
//!   khana-op-async  (handle, request)            -> the same (through khr_call_reply)
//!   khana-close     (handle)                     -> [:ok true]
//!
//! There is no runtime to boot and no thread of its own: a call runs on the caller's thread.  Calls may come
//! from any threads at once: reads see a snapshot each, redb runs one write at a time.

use std::collections::HashMap;
use std::ffi::{c_char, c_int, CStr};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::{Arc, Mutex, MutexGuard};

use crate::edn::{self, Value};
use crate::store::Store;

/// `khr_arg` of khana_host.h.
#[repr(C)]
pub struct Arg {
    kind: c_int,
    i: i64,
    p: *const u8,
    len: usize,
}

extern "C" {
    fn malloc(size: usize) -> *mut std::ffi::c_void;
    fn free(p: *mut std::ffi::c_void);
}

struct Open {
    path: std::path::PathBuf,
    store: Arc<Store>,
}

#[derive(Default)]
struct Khanas {
    next: i64,
    open: HashMap<i64, Open>,
}

fn khanas() -> MutexGuard<'static, Khanas> {
    static KHANAS: std::sync::OnceLock<Mutex<Khanas>> = std::sync::OnceLock::new();
    // the table is whole between statements, so a panic elsewhere leaves it usable
    KHANAS.get_or_init(Default::default).lock().unwrap_or_else(|e| e.into_inner())
}

fn store_of(handle: i64) -> Result<Arc<Store>, String> {
    khanas().open.get(&handle).map(|o| o.store.clone()).ok_or_else(|| format!("no khana with handle {handle}"))
}

fn open_file(path: &str, schema: &str, ids: &str) -> Result<Value, String> {
    // held over the opening, so that two openings of one file share its database
    let mut khanas = khanas();
    let key = std::fs::canonicalize(path).unwrap_or_else(|_| path.into());
    let store = match khanas.open.values().find(|o| o.path == key) {
        Some(o) => o.store.again(schema, ids)?,
        None => Store::open(path, schema, ids)?,
    };
    let path = std::fs::canonicalize(path).map_err(|e| e.to_string())?;
    khanas.next += 1;
    let handle = khanas.next;
    khanas.open.insert(handle, Open { path, store: Arc::new(store) });
    Ok(Value::Int(handle))
}

fn close(handle: i64) -> Result<Value, String> {
    let closed = khanas().open.remove(&handle);
    if let Some(o) = closed {
        o.store.sync()?;
    }
    Ok(Value::Bool(true))
}

enum Given<'a> {
    Int(i64),
    Text(&'a str),
}

/// None: no such function, or arguments it does not take.
fn call(name: &str, args: &[Given]) -> Option<Result<Value, String>> {
    use Given::{Int, Text};
    Some(match (name, args) {
        ("khana-open-file", [Text(path), Text(schema), Text(ids), Int(_readers)]) => open_file(path, schema, ids),
        ("khana-op" | "khana-op-async", [Int(h), Text(request)]) => {
            store_of(*h).and_then(|s| crate::op(&s, &edn::read(request)?))
        }
        ("khana-close", [Int(h)]) => close(*h),
        _ => return None,
    })
}

/// There is nothing to boot: the paths are those of a Racket, and are not looked at.
#[no_mangle]
pub extern "C" fn khr_start(
    _boot_dir: *const c_char,
    _collects_dir: *const c_char,
    _config_dir: *const c_char,
    _embed_rkt: *const c_char,
    _err: *mut c_char,
    _err_len: usize,
) -> c_int {
    0
}

/// # Safety
/// `name` is a C string, `args` holds `nargs` arguments whose bytes live for the call, `out` and `out_len` can be
/// written.
#[no_mangle]
pub unsafe extern "C" fn khr_call(
    name: *const c_char,
    args: *const Arg,
    nargs: c_int,
    out: *mut *mut u8,
    out_len: *mut usize,
) -> c_int {
    // a panic must not unwind into the host
    let result = catch_unwind(AssertUnwindSafe(|| {
        let name = CStr::from_ptr(name).to_str().ok()?;
        let args = std::slice::from_raw_parts(args, usize::try_from(nargs).ok()?);
        let given: Option<Vec<Given>> = args
            .iter()
            .map(|a| match a.kind {
                0 => Some(Given::Int(a.i)),
                1 if a.len == 0 => Some(Given::Text("")),
                1 => std::str::from_utf8(std::slice::from_raw_parts(a.p, a.len)).ok().map(Given::Text),
                _ => None,
            })
            .collect();
        call(name, &given?)
    }));
    let text = match result {
        Ok(Some(answer)) => crate::answer(answer),
        Ok(None) => return -2,
        Err(_) => crate::answer(Err("khana: the call panicked".into())),
    };
    let p = malloc(text.len().max(1)) as *mut u8;
    if p.is_null() {
        return -3;
    }
    std::ptr::copy_nonoverlapping(text.as_ptr(), p, text.len());
    *out = p;
    *out_len = text.len();
    0
}

/// khana-rkt hands a long read to another thread and waits on this one; here the caller's thread just does it.
///
/// # Safety
/// As `khr_call`.
#[no_mangle]
pub unsafe extern "C" fn khr_call_reply(
    name: *const c_char,
    args: *const Arg,
    nargs: c_int,
    out: *mut *mut u8,
    out_len: *mut usize,
) -> c_int {
    khr_call(name, args, nargs, out, out_len)
}

/// # Safety
/// `p` came from `khr_call` and is not used again.
#[no_mangle]
pub unsafe extern "C" fn khr_free(p: *mut u8) {
    free(p.cast())
}
