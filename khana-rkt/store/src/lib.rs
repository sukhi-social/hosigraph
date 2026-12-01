//! khana's index on redb, with what redb's reads do not check checked here.
//!
//! redb keeps a Merkle tree of checksums, but its read paths do not verify them
//! (redb issue #1334, closed as not planned): a damaged page can come back as
//! other data, or panic.  A khana is rebuilt from the events when it is known
//! to be damaged, so what it needs is to *know*.  This layer:
//!
//! * stores every record as `[xxh3-64 of (table, key, value)][value]` and checks
//!   it on every read; a mismatch is `KHS_CORRUPTED`;
//! * checks, on every range read, that keys come strictly in order and inside
//!   the range asked for (a damaged branch page shows up here);
//! * keeps, per table and in the same transaction, the count of records and the
//!   sum of their checksums, so a full verification notices records that went
//!   missing or appeared;
//! * catches every panic at the C boundary (`KHS_PANIC`; an abort cannot be
//!   caught, and stays a known limit);
//! * notes when redb ran its repair on open, so the caller can verify all.
//!
//! Keys and values are bytes; what they mean is khana-rkt's business.
use redb::{Builder, Database, Durability, ReadableDatabase, ReadableTable, TableDefinition, TableHandle};
use std::ffi::{c_char, CStr, CString};
use std::ops::Bound;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use xxhash_rust::xxh3::Xxh3;

pub const KHS_OK: i32 = 0;
pub const KHS_NOT_FOUND: i32 = 1;
pub const KHS_CORRUPTED: i32 = 2;
pub const KHS_PANIC: i32 = 3;
pub const KHS_ERROR: i32 = 4;
pub const KHS_BAD_ARG: i32 = 5;

const DIGESTS: TableDefinition<&str, &[u8]> = TableDefinition::new("__khana_digests");

pub struct Store {
    db: Database,
    repaired: bool,
    last_error: Mutex<CString>,
}

#[derive(Debug)]
pub enum Fail {
    Corrupted(String),
    Error(String),
    BadArg(String),
}
impl Fail {
    fn code(&self) -> i32 {
        match self {
            Fail::Corrupted(_) => KHS_CORRUPTED,
            Fail::Error(_) => KHS_ERROR,
            Fail::BadArg(_) => KHS_BAD_ARG,
        }
    }
    fn message(&self) -> &str {
        match self {
            Fail::Corrupted(s) | Fail::Error(s) | Fail::BadArg(s) => s,
        }
    }
}

/// redb's own errors: what says the file is damaged is Corrupted, the rest Error.
fn from_redb<E: std::fmt::Display + std::fmt::Debug>(e: E) -> Fail {
    let text = format!("{e}");
    let debug = format!("{e:?}");
    if debug.contains("Corrupted") || text.to_lowercase().contains("corrupt") {
        Fail::Corrupted(text)
    } else {
        Fail::Error(text)
    }
}

fn record_sum(table: &str, key: &[u8], value: &[u8]) -> u64 {
    let mut h = Xxh3::new();
    h.update(&(table.len() as u32).to_le_bytes());
    h.update(table.as_bytes());
    h.update(&(key.len() as u32).to_le_bytes());
    h.update(key);
    h.update(value);
    h.digest()
}

/// The stored form of a value: its checksum, then the value.
fn wrap(table: &str, key: &[u8], value: &[u8]) -> (u64, Vec<u8>) {
    let s = record_sum(table, key, value);
    let mut out = Vec::with_capacity(8 + value.len());
    out.extend_from_slice(&s.to_le_bytes());
    out.extend_from_slice(value);
    (s, out)
}

/// The value of a stored record, after checking it.
fn unwrap<'a>(table: &str, key: &[u8], stored: &'a [u8]) -> Result<(u64, &'a [u8]), Fail> {
    if stored.len() < 8 {
        return Err(Fail::Corrupted(format!("record in {table} shorter than its checksum")));
    }
    let s = u64::from_le_bytes(stored[..8].try_into().unwrap());
    let value = &stored[8..];
    if record_sum(table, key, value) != s {
        return Err(Fail::Corrupted(format!("checksum mismatch in {table}")));
    }
    Ok((s, value))
}

/// A table's digest: [count u64][sum of record checksums u64][xxh3 of those 16 bytes].
fn digest_encode(count: u64, sum: u64) -> Vec<u8> {
    let mut v = Vec::with_capacity(24);
    v.extend_from_slice(&count.to_le_bytes());
    v.extend_from_slice(&sum.to_le_bytes());
    let check = xxhash_rust::xxh3::xxh3_64(&v);
    v.extend_from_slice(&check.to_le_bytes());
    v
}
fn digest_decode(b: &[u8]) -> Result<(u64, u64), Fail> {
    if b.len() != 24 || xxhash_rust::xxh3::xxh3_64(&b[..16]) != u64::from_le_bytes(b[16..24].try_into().unwrap()) {
        return Err(Fail::Corrupted("a table digest is damaged".into()));
    }
    Ok((u64::from_le_bytes(b[..8].try_into().unwrap()), u64::from_le_bytes(b[8..16].try_into().unwrap())))
}

fn check_table_name(t: &str) -> Result<(), Fail> {
    if t.is_empty() || t.starts_with("__khana") {
        return Err(Fail::BadArg(format!("bad table name {t:?}")));
    }
    Ok(())
}

// ------------------------------------------------------------------ the Rust side

/// One change in a write: put (Some value) or delete (None).
pub struct Op<'a> {
    pub table: &'a str,
    pub key: &'a [u8],
    pub value: Option<&'a [u8]>,
}

impl Store {
    pub fn open(path: &str) -> Result<Store, Fail> {
        let repaired = Arc::new(AtomicBool::new(false));
        let flag = repaired.clone();
        let mut b = Builder::new();
        b.set_repair_callback(move |_| flag.store(true, Ordering::SeqCst));
        let db = b.create(path).map_err(from_redb)?;
        Ok(Store { db, repaired: repaired.load(Ordering::SeqCst), last_error: Mutex::new(CString::default()) })
    }

    pub fn repaired(&self) -> bool {
        self.repaired
    }

    /// All the changes in one transaction, with the digests.  `durable`: fsync
    /// now (otherwise kept as redb's Durability::None, made durable by the next
    /// durable write; a crash goes back to the last durable one, unharmed).
    pub fn write(&self, ops: &[Op], durable: bool) -> Result<(), Fail> {
        let mut tx = self.db.begin_write().map_err(from_redb)?;
        tx.set_durability(if durable { Durability::Immediate } else { Durability::None }).map_err(from_redb)?;
        {
            let mut digests = tx.open_table(DIGESTS).map_err(from_redb)?;
            let mut changes: std::collections::BTreeMap<&str, (i64, u64)> = Default::default();
            for op in ops {
                check_table_name(op.table)?;
                let def: TableDefinition<&[u8], &[u8]> = TableDefinition::new(op.table);
                let mut t = tx.open_table(def).map_err(from_redb)?;
                let entry = changes.entry(op.table).or_insert((0, 0));
                // what was there leaves the digest (checked: a damaged old record is not trusted)
                let old = match t.get(op.key).map_err(from_redb)? {
                    Some(g) => Some(unwrap(op.table, op.key, g.value())?.0),
                    None => None,
                };
                if let Some(s) = old {
                    entry.0 -= 1;
                    entry.1 = entry.1.wrapping_sub(s);
                }
                match op.value {
                    Some(v) => {
                        let (s, stored) = wrap(op.table, op.key, v);
                        t.insert(op.key, stored.as_slice()).map_err(from_redb)?;
                        entry.0 += 1;
                        entry.1 = entry.1.wrapping_add(s);
                    }
                    None => {
                        if old.is_some() {
                            t.remove(op.key).map_err(from_redb)?;
                        }
                    }
                }
            }
            for (table, (dc, ds)) in changes {
                let (c, s) = match digests.get(table).map_err(from_redb)? {
                    Some(g) => digest_decode(g.value())?,
                    None => (0, 0),
                };
                let nc = (c as i64 + dc) as u64;
                digests.insert(table, digest_encode(nc, s.wrapping_add(ds)).as_slice()).map_err(from_redb)?;
            }
        }
        tx.commit().map_err(from_redb)
    }

    pub fn get(&self, table: &str, key: &[u8]) -> Result<Option<Vec<u8>>, Fail> {
        check_table_name(table)?;
        let tx = self.db.begin_read().map_err(from_redb)?;
        let def: TableDefinition<&[u8], &[u8]> = TableDefinition::new(table);
        let t = match tx.open_table(def) {
            Ok(t) => t,
            Err(redb::TableError::TableDoesNotExist(_)) => return Ok(None),
            Err(e) => return Err(from_redb(e)),
        };
        let found = match t.get(key).map_err(from_redb)? {
            Some(g) => Some(unwrap(table, key, g.value())?.1.to_vec()),
            None => None,
        };
        Ok(found)
    }

    /// Up to `limit` records with lo <= key < hi (None: open), in key order or
    /// reversed; each checked, and their order and bounds checked.
    pub fn range(&self, table: &str, lo: Option<&[u8]>, hi: Option<&[u8]>, reverse: bool, limit: usize)
                 -> Result<Vec<(Vec<u8>, Vec<u8>)>, Fail> {
        check_table_name(table)?;
        let tx = self.db.begin_read().map_err(from_redb)?;
        let def: TableDefinition<&[u8], &[u8]> = TableDefinition::new(table);
        let t = match tx.open_table(def) {
            Ok(t) => t,
            Err(redb::TableError::TableDoesNotExist(_)) => return Ok(vec![]),
            Err(e) => return Err(from_redb(e)),
        };
        let lob = match lo { Some(k) => Bound::Included(k), None => Bound::Unbounded };
        let hib = match hi { Some(k) => Bound::Excluded(k), None => Bound::Unbounded };
        let range = t.range((lob, hib)).map_err(from_redb)?;
        let mut out: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
        let mut take = |item: Result<(redb::AccessGuard<&[u8]>, redb::AccessGuard<&[u8]>), redb::StorageError>|
                        -> Result<bool, Fail> {
            let (k, v) = item.map_err(from_redb)?;
            let key = k.value();
            if lo.is_some_and(|l| key < l) || hi.is_some_and(|h| key >= h) {
                return Err(Fail::Corrupted(format!("a key outside the range came back from {table}")));
            }
            if let Some((prev, _)) = out.last() {
                let ordered = if reverse { key < prev.as_slice() } else { key > prev.as_slice() };
                if !ordered {
                    return Err(Fail::Corrupted(format!("keys out of order in {table}")));
                }
            }
            let (_, value) = unwrap(table, key, v.value())?;
            out.push((key.to_vec(), value.to_vec()));
            Ok(out.len() < limit)
        };
        if reverse {
            for item in range.rev() { if !take(item)? { break; } }
        } else {
            for item in range { if !take(item)? { break; } }
        }
        Ok(out)
    }

    /// redb's check_integrity, then every record of every table read and
    /// checked, and the counts and sums held up against the digests.
    pub fn verify(&mut self) -> Result<u64, Fail> {
        match self.db.check_integrity() {
            Ok(true) => {}
            Ok(false) => return Err(Fail::Corrupted("check_integrity repaired the file".into())),
            Err(e) => return Err(from_redb(e)),
        }
        let tx = self.db.begin_read().map_err(from_redb)?;
        let digests = match tx.open_table(DIGESTS) {
            Ok(t) => Some(t),
            Err(redb::TableError::TableDoesNotExist(_)) => None,
            Err(e) => return Err(from_redb(e)),
        };
        let mut total = 0u64;
        let names: Vec<String> = tx.list_tables().map_err(from_redb)?
            .map(|h| h.name().to_string()).filter(|n| !n.starts_with("__khana")).collect();
        for name in &names {
            let def: TableDefinition<&[u8], &[u8]> = TableDefinition::new(name);
            let t = tx.open_table(def).map_err(from_redb)?;
            let (mut count, mut sum) = (0u64, 0u64);
            let mut prev: Option<Vec<u8>> = None;
            for item in t.iter().map_err(from_redb)? {
                let (k, v) = item.map_err(from_redb)?;
                let key = k.value();
                if prev.as_deref().is_some_and(|p| key <= p) {
                    return Err(Fail::Corrupted(format!("keys out of order in {name}")));
                }
                let (s, _) = unwrap(name, key, v.value())?;
                count += 1;
                sum = sum.wrapping_add(s);
                prev = Some(key.to_vec());
            }
            let want = match &digests {
                Some(d) => match d.get(name.as_str()).map_err(from_redb)? {
                    Some(g) => digest_decode(g.value())?,
                    None => (0, 0),
                },
                None => (0, 0),
            };
            if (count, sum) != want {
                return Err(Fail::Corrupted(format!(
                    "{name}: {count} records read, the digest says {} (or their sum differs)", want.0)));
            }
            total += count;
        }
        Ok(total)
    }
}

// ------------------------------------------------------------------ the C ABI
//
// Every function returns a KHS_ code; on anything but OK and NOT_FOUND,
// khs_last_error(store) says what.  Buffers given back are freed with khs_free.
// Packed records: [u32 LE key length][key][u32 LE value length][value] …
// A write's ops: [u8 op: 1 put, 2 delete][u16 LE table length][table]
//                [u32 LE key length][key] and, for a put, [u32 LE value length][value].

fn guard<F: FnOnce() -> Result<i32, Fail>>(store: Option<&Store>, f: F) -> i32 {
    let r = catch_unwind(AssertUnwindSafe(f));
    let (code, msg) = match r {
        Ok(Ok(code)) => return code,
        Ok(Err(fail)) => (fail.code(), fail.message().to_string()),
        Err(p) => {
            let what = p.downcast_ref::<String>().cloned()
                .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_else(|| "panic".into());
            (KHS_PANIC, format!("redb panicked (taken as damage): {what}"))
        }
    };
    if let Some(s) = store {
        if let Ok(mut e) = s.last_error.lock() {
            *e = CString::new(msg.replace('\0', " ")).unwrap_or_default();
        }
    }
    code
}

unsafe fn slice<'a>(p: *const u8, n: usize) -> &'a [u8] {
    if n == 0 { &[] } else { std::slice::from_raw_parts(p, n) }
}

fn give(buf: Vec<u8>, out: *mut *mut u8, out_len: *mut usize) {
    let mut b = buf.into_boxed_slice();
    unsafe {
        *out_len = b.len();
        *out = b.as_mut_ptr();
    }
    std::mem::forget(b);
}

/// Open (or make) the file at `path`.  `*repaired` is 1 when redb had to repair it.
#[no_mangle]
pub extern "C" fn khs_open(path: *const c_char, out: *mut *mut Store, repaired: *mut i32,
                           err: *mut c_char, err_len: usize) -> i32 {
    let mut message = String::new();
    let code = guard(None, || {
        let p = unsafe { CStr::from_ptr(path) }.to_str().map_err(|_| Fail::BadArg("path is not UTF-8".into()))?;
        match Store::open(p) {
            Ok(s) => {
                unsafe {
                    *repaired = s.repaired() as i32;
                    *out = Box::into_raw(Box::new(s));
                }
                Ok(KHS_OK)
            }
            Err(f) => { message = f.message().to_string(); Err(f) }
        }
    });
    if code != KHS_OK && !err.is_null() && err_len > 0 {
        let bytes = message.as_bytes();
        let n = bytes.len().min(err_len - 1);
        unsafe {
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), err as *mut u8, n);
            *err.add(n) = 0;
        }
    }
    code
}

#[no_mangle]
pub extern "C" fn khs_close(s: *mut Store) {
    if !s.is_null() {
        let _ = catch_unwind(AssertUnwindSafe(|| unsafe { drop(Box::from_raw(s)) }));
    }
}

/// The last error of this store, as text (valid until the next call on it).
#[no_mangle]
pub extern "C" fn khs_last_error(s: *const Store) -> *const c_char {
    let s = unsafe { &*s };
    match s.last_error.lock() {
        Ok(e) => e.as_ptr(),
        Err(_) => std::ptr::null(),
    }
}

#[no_mangle]
pub extern "C" fn khs_free(p: *mut u8, n: usize) {
    if !p.is_null() {
        unsafe { drop(Box::from_raw(std::ptr::slice_from_raw_parts_mut(p, n))) }
    }
}

fn parse_ops(b: &[u8]) -> Result<Vec<Op<'_>>, Fail> {
    let bad = || Fail::BadArg("malformed ops".into());
    let mut ops = Vec::new();
    let mut i = 0;
    let take = |i: &mut usize, n: usize| -> Result<&[u8], Fail> {
        let s = b.get(*i..*i + n).ok_or_else(bad)?;
        *i += n;
        Ok(s)
    };
    while i < b.len() {
        let op = take(&mut i, 1)?[0];
        let tl = u16::from_le_bytes(take(&mut i, 2)?.try_into().unwrap()) as usize;
        let table = std::str::from_utf8(take(&mut i, tl)?).map_err(|_| bad())?;
        let kl = u32::from_le_bytes(take(&mut i, 4)?.try_into().unwrap()) as usize;
        let key = take(&mut i, kl)?;
        let value = match op {
            1 => {
                let vl = u32::from_le_bytes(take(&mut i, 4)?.try_into().unwrap()) as usize;
                Some(take(&mut i, vl)?)
            }
            2 => None,
            _ => return Err(bad()),
        };
        ops.push(Op { table, key, value });
    }
    Ok(ops)
}

#[no_mangle]
pub extern "C" fn khs_write(s: *mut Store, ops: *const u8, ops_len: usize, durable: i32) -> i32 {
    let store = unsafe { &*s };
    guard(Some(store), || {
        let b = unsafe { slice(ops, ops_len) };
        store.write(&parse_ops(b)?, durable != 0)?;
        Ok(KHS_OK)
    })
}

#[no_mangle]
pub extern "C" fn khs_get(s: *mut Store, table: *const u8, table_len: usize, key: *const u8, key_len: usize,
                          out: *mut *mut u8, out_len: *mut usize) -> i32 {
    let store = unsafe { &*s };
    guard(Some(store), || {
        let t = std::str::from_utf8(unsafe { slice(table, table_len) }).map_err(|_| Fail::BadArg("table".into()))?;
        match store.get(t, unsafe { slice(key, key_len) })? {
            Some(v) => { give(v, out, out_len); Ok(KHS_OK) }
            None => Ok(KHS_NOT_FOUND),
        }
    })
}

/// lo / hi with length usize::MAX mean "open".
#[no_mangle]
pub extern "C" fn khs_range(s: *mut Store, table: *const u8, table_len: usize,
                            lo: *const u8, lo_len: usize, hi: *const u8, hi_len: usize,
                            reverse: i32, limit: u32, out: *mut *mut u8, out_len: *mut usize) -> i32 {
    let store = unsafe { &*s };
    guard(Some(store), || {
        let t = std::str::from_utf8(unsafe { slice(table, table_len) }).map_err(|_| Fail::BadArg("table".into()))?;
        let lo = if lo_len == usize::MAX { None } else { Some(unsafe { slice(lo, lo_len) }) };
        let hi = if hi_len == usize::MAX { None } else { Some(unsafe { slice(hi, hi_len) }) };
        let rows = store.range(t, lo, hi, reverse != 0, limit.max(1) as usize)?;
        let mut buf = Vec::new();
        for (k, v) in rows {
            buf.extend_from_slice(&(k.len() as u32).to_le_bytes());
            buf.extend_from_slice(&k);
            buf.extend_from_slice(&(v.len() as u32).to_le_bytes());
            buf.extend_from_slice(&v);
        }
        give(buf, out, out_len);
        Ok(KHS_OK)
    })
}

/// Verify everything (see Store::verify); `*records` is how many were read.
#[no_mangle]
pub extern "C" fn khs_verify(s: *mut Store, records: *mut u64) -> i32 {
    let store = unsafe { &mut *s };
    let code = {
        let p = store as *mut Store;
        guard(Some(unsafe { &*p }), || {
            let n = unsafe { &mut *p }.verify()?;
            unsafe { *records = n };
            Ok(KHS_OK)
        })
    };
    code
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tmp(name: &str) -> String {
        let d = std::env::temp_dir().join(format!("khana-store-test-{name}-{}", std::process::id()));
        let _ = std::fs::remove_file(&d);
        d.to_string_lossy().into_owned()
    }

    #[test]
    fn write_read_range_verify() {
        let path = tmp("basic");
        let mut s = Store::open(&path).unwrap();
        let keys: Vec<[u8; 4]> = (0u32..100).map(|i| i.to_be_bytes()).collect();
        let ops: Vec<Op> = keys.iter().map(|k| Op { table: "ave", key: k, value: Some(b"v") }).collect();
        s.write(&ops, false).unwrap();
        s.write(&[Op { table: "ave", key: &keys[5], value: None }], true).unwrap();
        assert_eq!(s.get("ave", &keys[4]).unwrap().as_deref(), Some(&b"v"[..]));
        assert_eq!(s.get("ave", &keys[5]).unwrap(), None);
        let newest = s.range("ave", Some(&keys[0]), Some(&keys[10]), true, 3).unwrap();
        assert_eq!(newest.iter().map(|(k, _)| k[3]).collect::<Vec<_>>(), vec![9, 8, 7]);
        assert_eq!(s.verify().unwrap(), 99);
        drop(s);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn a_changed_value_is_caught() {
        // the checksum covers the table, the key and the value
        let (sum, stored) = wrap("ave", b"k", b"value");
        assert!(unwrap("ave", b"k", &stored).is_ok());
        let mut bad = stored.clone();
        *bad.last_mut().unwrap() ^= 1;
        assert!(matches!(unwrap("ave", b"k", &bad), Err(Fail::Corrupted(_))));
        assert!(matches!(unwrap("ave", b"other", &stored), Err(Fail::Corrupted(_))));
        assert!(matches!(unwrap("eav", b"k", &stored), Err(Fail::Corrupted(_))));
        assert_eq!(sum, record_sum("ave", b"k", b"value"));
    }
}
