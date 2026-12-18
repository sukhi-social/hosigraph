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
//!
//! # Sharing a file with other processes
//!
//! A store is opened in one of three ways ([`Sharing`]):
//!
//! * `Exclusive` (what `khs_open` does): this process alone has the file.  A
//!   write may be left for a later one to make durable (`durable` = 0).
//! * `SharedWriter`: this process writes, and other processes may read the
//!   file at the same time, each seeing the newest commit when its read
//!   starts (redb's `ConcurrencyMode::SingleWriter`).  Every write is durable:
//!   redb keeps a write that is not durable in this process's memory only,
//!   where no other process could read it.
//! * `Reader`: read only, beside a `SharedWriter` (or with no writer at all).
//!   A write is `KHS_READ_ONLY`.  `khs_replaced` says when the file at the
//!   path is no longer the one opened (a khana made again and swapped in), so
//!   the reader can open it afresh.
//!
//! An open that another process's way of opening rules out (an `Exclusive`
//! open beside a reader, a reader beside an `Exclusive` writer, a second
//! writer) is `KHS_BUSY`.
//!
//! # Safety
//!
//! The `khs_*` functions are the C ABI, and each is `unsafe`: it reads and
//! writes through the pointers it is given.  A `Store` or `Snapshot` pointer
//! is one this library gave and has not freed (a snapshot may outlive its
//! store); a byte pointer with a length points at that many readable bytes
//! (any pointer when the length is 0, or a length of `usize::MAX` where "open"
//! is allowed); an out pointer points at writable memory of its type; a path
//! is a NUL-terminated string; a buffer given back is freed once, with
//! `khs_free` and the length that came with it.  `khs_snap_exists`'s `out`
//! points at as many writable bytes as there are prefixes, and `khs_open`'s
//! `err`, when it is not null and `err_len` is not 0, at `err_len` writable
//! bytes.
//!
//! Calls on one store may come from several threads, except that
//! `khs_verify` and `khs_verify2` need the store to themselves: no other call
//! on it may run while they do.  `khs_close` comes after every other call on
//! the store has returned, and the store is not used after it; its snapshots
//! may still be used, and are freed with `khs_snapshot_close`, which likewise
//! comes after every other call on the snapshot has returned.
//!
//! The text `khs_last_error` (or `khs_snapshot_last_error`) gives belongs to
//! the store (or snapshot), and the next failing call on it frees it.  So from
//! the call to `khs_last_error` until the text is copied, no other call on that
//! store (or snapshot) is running, from this thread or any other: none that
//! began earlier and has not returned, and none that starts.
//! `khs_last_error_into` and `khs_snapshot_last_error_into` have no such
//! rule: they copy the text into `out` (`cap` writable bytes) while it is
//! locked, and may be called while other calls run.
use redb::{Builder, ConcurrencyMode, Database, Durability, ReadOnlyDatabase, ReadOnlyTable, ReadTransaction,
           ReadableDatabase, ReadableTable, TableDefinition, TableHandle};
use std::collections::HashMap;
use std::ffi::{c_char, CStr, CString};
use std::ops::Bound;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use xxhash_rust::xxh3::Xxh3;

/// A key and its value.
pub type Record = (Vec<u8>, Vec<u8>);
type RangeItem<'a> = Result<(redb::AccessGuard<'a, &'static [u8]>, redb::AccessGuard<'a, &'static [u8]>), redb::StorageError>;

pub const KHS_OK: i32 = 0;
pub const KHS_NOT_FOUND: i32 = 1;
pub const KHS_CORRUPTED: i32 = 2;
pub const KHS_PANIC: i32 = 3;
pub const KHS_ERROR: i32 = 4;
pub const KHS_BAD_ARG: i32 = 5;
/// The file is open in another process in a way that rules this open out.
pub const KHS_BUSY: i32 = 6;
/// A write to a store opened as a reader.
pub const KHS_READ_ONLY: i32 = 7;

/// How this process shares the file with others (see the crate's documentation).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Sharing {
    Exclusive,
    SharedWriter,
    Reader,
}

impl Sharing {
    fn from_code(c: i32) -> Result<Sharing, Fail> {
        match c {
            0 => Ok(Sharing::Exclusive),
            1 => Ok(Sharing::SharedWriter),
            2 => Ok(Sharing::Reader),
            _ => Err(Fail::BadArg(format!("sharing {c}: 0 exclusive, 1 shared writer, 2 reader"))),
        }
    }
    fn code(self) -> i32 {
        match self {
            Sharing::Exclusive => 0,
            Sharing::SharedWriter => 1,
            Sharing::Reader => 2,
        }
    }
}

enum Db {
    Writer(Database),
    Reader(ReadOnlyDatabase),
}

impl Db {
    fn begin_read(&self) -> Result<ReadTransaction, Fail> {
        match self {
            Db::Writer(d) => d.begin_read().map_err(from_redb),
            Db::Reader(d) => d.begin_read().map_err(from_redb),
        }
    }
}

const DIGESTS: TableDefinition<&str, &[u8]> = TableDefinition::new("__khana_digests");

pub struct Store {
    db: Db,
    sharing: Sharing,
    repaired: bool,
    path: String,
    /// The file opened, as (device, inode), where the system says so: to tell when another file is put at the path.
    identity: Option<(u64, u64)>,
    last_error: Mutex<CString>,
}

#[cfg(unix)]
fn identity_of(path: &str) -> Option<(u64, u64)> {
    use std::os::unix::fs::MetadataExt;
    std::fs::metadata(path).ok().map(|m| (m.dev(), m.ino()))
}

// Elsewhere (Windows) a file that is open cannot be replaced, so there is nothing to tell.
#[cfg(not(unix))]
fn identity_of(_path: &str) -> Option<(u64, u64)> {
    None
}

#[derive(Debug)]
pub enum Fail {
    Corrupted(String),
    Error(String),
    BadArg(String),
    Busy(String),
    ReadOnly(String),
}
impl Fail {
    fn code(&self) -> i32 {
        match self {
            Fail::Corrupted(_) => KHS_CORRUPTED,
            Fail::Error(_) => KHS_ERROR,
            Fail::BadArg(_) => KHS_BAD_ARG,
            Fail::Busy(_) => KHS_BUSY,
            Fail::ReadOnly(_) => KHS_READ_ONLY,
        }
    }
    fn message(&self) -> &str {
        match self {
            Fail::Corrupted(s) | Fail::Error(s) | Fail::BadArg(s) | Fail::Busy(s) | Fail::ReadOnly(s) => s,
        }
    }
}

/// redb's own errors: what says the file is damaged is Corrupted, what says another process has it open in
/// a way that rules this open out is Busy, the rest Error.
fn from_redb<E: std::fmt::Display + std::fmt::Debug>(e: E) -> Fail {
    let text = format!("{e}");
    let debug = format!("{e:?}");
    if debug.contains("DatabaseAlreadyOpen") || debug.contains("LockProtocolMismatch") {
        Fail::Busy(text)
    } else if debug.contains("Corrupted") || text.to_lowercase().contains("corrupt") {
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

/// The bytes of KHANA_CACHE_MB, redb's page cache of each store opened (redb's own default is 1 GiB).
/// None (keep the default) when it is not set or is not a number of MiB that fits.
fn cache_bytes(mb: Option<String>) -> Option<usize> {
    mb?.trim().parse::<usize>().ok()?.checked_mul(1 << 20)
}

impl Store {
    pub fn open(path: &str) -> Result<Store, Fail> {
        Store::open_with(path, Sharing::Exclusive)
    }

    /// Open (a writer: or make) the file at `path`, shared with other processes as `sharing` says.  A reader
    /// does not make the file, and does not repair it: a file that needs repair waits for its writer.
    pub fn open_with(path: &str, sharing: Sharing) -> Result<Store, Fail> {
        let repaired = Arc::new(AtomicBool::new(false));
        let flag = repaired.clone();
        let mut b = Builder::new();
        b.set_repair_callback(move |_| flag.store(true, Ordering::SeqCst));
        if let Some(bytes) = cache_bytes(std::env::var("KHANA_CACHE_MB").ok()) {
            b.set_cache_size(bytes);
        }
        b.set_concurrency_mode(match sharing {
            Sharing::Exclusive => ConcurrencyMode::ExclusiveWriter,
            Sharing::SharedWriter | Sharing::Reader => ConcurrencyMode::SingleWriter,
        });
        // The identity kept must be that of the file opened.  It is read before and after the open: if another
        // file was put at the path in between, which of the two was opened is not known, so open again.
        let mut tries = 0;
        let (db, identity) = loop {
            let before = identity_of(path);
            let db = match sharing {
                Sharing::Reader => Db::Reader(b.open_read_only(path).map_err(from_redb)?),
                _ => Db::Writer(b.create(path).map_err(from_redb)?),
            };
            let after = identity_of(path);
            // before is None when the open made the file (a writer): nothing could be put there in between
            if before == after || before.is_none() {
                break (db, after);
            }
            tries += 1;
            if tries >= 8 {
                return Err(Fail::Busy(format!("{path} keeps being replaced while it is opened")));
            }
            drop(db);
        };
        Ok(Store { db, sharing, repaired: repaired.load(Ordering::SeqCst), path: path.to_string(),
                   identity, last_error: Mutex::new(CString::default()) })
    }

    pub fn repaired(&self) -> bool {
        self.repaired
    }

    pub fn sharing(&self) -> Sharing {
        self.sharing
    }

    /// Is the file at the path no longer the one this store opened (taken away, or another put there)?
    /// Always false where the system cannot say (and cannot replace an open file: Windows).
    pub fn replaced(&self) -> bool {
        match self.identity {
            Some(id) => identity_of(&self.path) != Some(id),
            None => false,
        }
    }

    /// All the changes in one transaction, with the digests.  `durable`: fsync
    /// now (otherwise kept as redb's Durability::None, made durable by the next
    /// durable write; a crash goes back to the last durable one, unharmed).
    /// A `SharedWriter` makes every write durable, whatever `durable` says: one that is not lives only in this
    /// process's memory, where the readers in other processes cannot see it.
    pub fn write(&self, ops: &[Op], durable: bool) -> Result<(), Fail> {
        let db = match &self.db {
            Db::Writer(d) => d,
            Db::Reader(_) => return Err(Fail::ReadOnly("this store was opened as a reader".into())),
        };
        let durable = durable || self.sharing == Sharing::SharedWriter;
        let mut tx = db.begin_write().map_err(from_redb)?;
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
        let tx = self.db.begin_read()?;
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
                 -> Result<Vec<Record>, Fail> {
        check_table_name(table)?;
        let tx = self.db.begin_read()?;
        let def: TableDefinition<&[u8], &[u8]> = TableDefinition::new(table);
        let t = match tx.open_table(def) {
            Ok(t) => t,
            Err(redb::TableError::TableDoesNotExist(_)) => return Ok(vec![]),
            Err(e) => return Err(from_redb(e)),
        };
        let mut out = Vec::new();
        range_in(&t, table, lo, hi, reverse, limit, &mut |k, v| out.push((k.to_vec(), v.to_vec())))?;
        Ok(out)
    }

    /// A snapshot: what is committed now, read for as long as it is kept, while
    /// writes go on.
    pub fn snapshot(&self) -> Result<Snapshot, Fail> {
        Ok(Snapshot { tx: self.db.begin_read()?, tables: Mutex::new(HashMap::new()),
                      last_error: Mutex::new(CString::default()) })
    }

    /// redb's check_integrity, then every record of every table read and
    /// checked, and the counts and sums held up against the digests.  redb
    /// cannot check its own structure while a snapshot is open, nor from a
    /// reader (its check commits); then only the records are checked, and the
    /// second result is false.
    pub fn verify(&mut self) -> Result<(u64, bool), Fail> {
        let whole = match &mut self.db {
            Db::Reader(_) => false,
            Db::Writer(d) => match d.check_integrity() {
                Ok(true) => true,
                Ok(false) => return Err(Fail::Corrupted("check_integrity repaired the file".into())),
                Err(redb::DatabaseError::TransactionInProgress) => false,
                Err(e) => return Err(from_redb(e)),
            },
        };
        let tx = self.db.begin_read()?;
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
        // a table with a digest but missing from the catalog: its records went missing
        // (a table this store wrote to stays listed, even when emptied)
        if let Some(d) = &digests {
            for row in d.iter().map_err(from_redb)? {
                let (n, g) = row.map_err(from_redb)?;
                let (count, sum) = digest_decode(g.value())?;
                if (count, sum) != (0, 0) && !names.iter().any(|x| x == n.value()) {
                    return Err(Fail::Corrupted(format!(
                        "{}: the digest says {count} records, but the table is gone", n.value())));
                }
            }
        }
        Ok((total, whole))
    }
}

type Table = ReadOnlyTable<&'static [u8], &'static [u8]>;

/// Records with lo <= key < hi, checked (checksum, order, bounds), given to
/// `each` until `limit` of them.
fn range_in<T: ReadableTable<&'static [u8], &'static [u8]>>(
    t: &T, table: &str, lo: Option<&[u8]>, hi: Option<&[u8]>, reverse: bool, limit: usize,
    each: &mut dyn FnMut(&[u8], &[u8])) -> Result<usize, Fail> {
    let lob = match lo { Some(k) => Bound::Included(k), None => Bound::Unbounded };
    let hib = match hi { Some(k) => Bound::Excluded(k), None => Bound::Unbounded };
    let range = t.range((lob, hib)).map_err(from_redb)?;
    let mut prev: Vec<u8> = Vec::new();
    let mut n = 0usize;
    let mut take = |item: RangeItem|
                    -> Result<bool, Fail> {
        let (k, v) = item.map_err(from_redb)?;
        let key = k.value();
        if lo.is_some_and(|l| key < l) || hi.is_some_and(|h| key >= h) {
            return Err(Fail::Corrupted(format!("a key outside the range came back from {table}")));
        }
        if n > 0 {
            let ordered = if reverse { key < prev.as_slice() } else { key > prev.as_slice() };
            if !ordered {
                return Err(Fail::Corrupted(format!("keys out of order in {table}")));
            }
        }
        let (_, value) = unwrap(table, key, v.value())?;
        each(key, value);
        prev.clear();
        prev.extend_from_slice(key);
        n += 1;
        Ok(n < limit)
    };
    if reverse {
        for item in range.rev() { if !take(item)? { break; } }
    } else {
        for item in range { if !take(item)? { break; } }
    }
    Ok(n)
}

/// A read snapshot (a redb read transaction), with its tables opened once.
pub struct Snapshot {
    tx: ReadTransaction,
    tables: Mutex<HashMap<String, Option<std::sync::Arc<Table>>>>,
    last_error: Mutex<CString>,
}

impl Snapshot {
    fn table(&self, name: &str) -> Result<Option<std::sync::Arc<Table>>, Fail> {
        check_table_name(name)?;
        let mut tables = self.tables.lock().map_err(|_| Fail::Error("snapshot lock".into()))?;
        if let Some(t) = tables.get(name) {
            return Ok(t.clone());
        }
        let def: TableDefinition<&[u8], &[u8]> = TableDefinition::new(name);
        let t = match self.tx.open_table(def) {
            Ok(t) => Some(std::sync::Arc::new(t)),
            Err(redb::TableError::TableDoesNotExist(_)) => None,
            Err(e) => return Err(from_redb(e)),
        };
        tables.insert(name.to_string(), t.clone());
        Ok(t)
    }

    pub fn get(&self, table: &str, key: &[u8]) -> Result<Option<Vec<u8>>, Fail> {
        let Some(t) = self.table(table)? else { return Ok(None) };
        let found = match t.get(key).map_err(from_redb)? {
            Some(g) => Some(unwrap(table, key, g.value())?.1.to_vec()),
            None => None,
        };
        Ok(found)
    }

    /// Records with lo <= key < hi, packed for the C side.
    pub fn range_packed(&self, table: &str, lo: Option<&[u8]>, hi: Option<&[u8]>, reverse: bool, limit: usize)
                        -> Result<Vec<u8>, Fail> {
        let mut buf = Vec::new();
        if let Some(t) = self.table(table)? {
            range_in(t.as_ref(), table, lo, hi, reverse, limit, &mut |k, v| {
                buf.extend_from_slice(&(k.len() as u32).to_le_bytes());
                buf.extend_from_slice(k);
                buf.extend_from_slice(&(v.len() as u32).to_le_bytes());
                buf.extend_from_slice(v);
            })?;
        }
        Ok(buf)
    }

    /// For each prefix, is there a key that starts with it?
    pub fn exists_many(&self, table: &str, prefixes: &[&[u8]]) -> Result<Vec<u8>, Fail> {
        let Some(t) = self.table(table)? else { return Ok(vec![0; prefixes.len()]) };
        let mut out = Vec::with_capacity(prefixes.len());
        for p in prefixes {
            let mut found = 0u8;
            if let Some(item) = t.range((Bound::Included(*p), Bound::Unbounded)).map_err(from_redb)?.next() {
                let (k, v) = item.map_err(from_redb)?;
                // checked like every other read: a damaged key must not pass for a match
                unwrap(table, k.value(), v.value())?;
                if k.value().starts_with(p) { found = 1; }
            }
            out.push(found);
        }
        Ok(out)
    }

    /// How many keys lo <= key < hi, counting no further than `cap` (for
    /// estimates: the records are not checked).
    pub fn count(&self, table: &str, lo: Option<&[u8]>, hi: Option<&[u8]>, cap: u64) -> Result<u64, Fail> {
        let Some(t) = self.table(table)? else { return Ok(0) };
        let lob = match lo { Some(k) => Bound::Included(k), None => Bound::Unbounded };
        let hib = match hi { Some(k) => Bound::Excluded(k), None => Bound::Unbounded };
        let mut n = 0u64;
        for item in t.range((lob, hib)).map_err(from_redb)? {
            item.map_err(from_redb)?;
            n += 1;
            if n >= cap { break; }
        }
        Ok(n)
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
    guard_into(store.map(|s| &s.last_error), f)
}

fn guard_into<F: FnOnce() -> Result<i32, Fail>>(slot: Option<&Mutex<CString>>, f: F) -> i32 {
    let (code, msg) = guard_msg(f);
    if let (Some(s), Some(msg)) = (slot, msg) {
        record(s, &msg);
    }
    code
}

/// The error slot, locked.  A panic while it was held (none can happen: only
/// a whole CString is ever put in) would poison it, but what it holds is still
/// a whole text, so it is used anyway: errors stay recorded and readable.
fn error_slot(slot: &Mutex<CString>) -> std::sync::MutexGuard<'_, CString> {
    slot.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
}

fn record(slot: &Mutex<CString>, msg: &str) {
    let text = CString::new(msg.replace('\0', " ")).unwrap_or_default();
    *error_slot(slot) = text;
}

/// Run f, catching a panic; the code, and the message when it failed.
fn guard_msg<F: FnOnce() -> Result<i32, Fail>>(f: F) -> (i32, Option<String>) {
    finish(catch_unwind(AssertUnwindSafe(f)))
}

fn finish(r: std::thread::Result<Result<i32, Fail>>) -> (i32, Option<String>) {
    match r {
        Ok(Ok(code)) => (code, None),
        Ok(Err(fail)) => (fail.code(), Some(fail.message().to_string())),
        Err(p) => {
            let what = p.downcast_ref::<String>().cloned()
                .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_else(|| "panic".into());
            (KHS_PANIC, Some(format!("redb panicked (taken as damage): {what}")))
        }
    }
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
///
/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_open(path: *const c_char, out: *mut *mut Store, repaired: *mut i32,
                           err: *mut c_char, err_len: usize) -> i32 {
    unsafe { open_into(path, 0, out, repaired, err, err_len) }
}

/// Open the file at `path` shared as `sharing` says: 0 exclusive (as `khs_open`), 1 a writer that other
/// processes may read beside, 2 a reader (see the crate's documentation).  `KHS_BUSY` when another
/// process has the file open in a way that rules this out.
///
/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_open_shared(path: *const c_char, sharing: i32, out: *mut *mut Store, repaired: *mut i32,
                                  err: *mut c_char, err_len: usize) -> i32 {
    unsafe { open_into(path, sharing, out, repaired, err, err_len) }
}

/// How the store was opened: 0 exclusive, 1 shared writer, 2 reader.
///
/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_sharing(s: *const Store) -> i32 {
    unsafe { &*s }.sharing().code()
}

/// 1 when the file at the store's path is no longer the one it opened (gone, or another put there), so a
/// reader should open it afresh; 0 otherwise, and always 0 where the system cannot tell.
///
/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_replaced(s: *const Store) -> i32 {
    catch_unwind(AssertUnwindSafe(|| unsafe { &*s }.replaced() as i32)).unwrap_or(0)
}

unsafe fn open_into(path: *const c_char, sharing: i32, out: *mut *mut Store, repaired: *mut i32,
                    err: *mut c_char, err_len: usize) -> i32 {
    let (code, message) = guard_msg(|| {
        let p = unsafe { CStr::from_ptr(path) }.to_str().map_err(|_| Fail::BadArg("path is not UTF-8".into()))?;
        let s = Store::open_with(p, Sharing::from_code(sharing)?)?;
        unsafe {
            *repaired = s.repaired() as i32;
            *out = Box::into_raw(Box::new(s));
        }
        Ok(KHS_OK)
    });
    if code != KHS_OK && !err.is_null() && err_len > 0 {
        let bytes = message.as_deref().unwrap_or("").as_bytes();
        let n = bytes.len().min(err_len - 1);
        unsafe {
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), err as *mut u8, n);
            *err.add(n) = 0;
        }
    }
    code
}

/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_close(s: *mut Store) {
    if !s.is_null() {
        let _ = catch_unwind(AssertUnwindSafe(|| unsafe { drop(Box::from_raw(s)) }));
    }
}

/// The last error of this store, as text: copy it before another call on
/// the store can start (see the crate's Safety section).
///
/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_last_error(s: *const Store) -> *const c_char {
    let s = unsafe { &*s };
    error_slot(&s.last_error).as_ptr()
}

/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_free(p: *mut u8, n: usize) {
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

/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_write(s: *mut Store, ops: *const u8, ops_len: usize, durable: i32) -> i32 {
    let store = unsafe { &*s };
    guard(Some(store), || {
        let b = unsafe { slice(ops, ops_len) };
        store.write(&parse_ops(b)?, durable != 0)?;
        Ok(KHS_OK)
    })
}

/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_get(s: *mut Store, table: *const u8, table_len: usize, key: *const u8, key_len: usize,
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
///
/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_range(s: *mut Store, table: *const u8, table_len: usize,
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

/// Verify everything (see Store::verify); `*records` is how many were read,
/// `*whole` 1 when redb's own check ran too.
///
/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_verify2(s: *mut Store, records: *mut u64, whole: *mut i32) -> i32 {
    verify_into(s, records, whole)
}

/// The first form, kept as it was: `*records` is how many were read, and it
/// fails (KHS_ERROR) when redb's own check could not run because a snapshot
/// is open, so a caller of this form never takes a partial check for a whole one.
///
/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_verify(s: *mut Store, records: *mut u64) -> i32 {
    verify_into(s, records, std::ptr::null_mut())
}

// whole null: the check must be whole
fn verify_into(s: *mut Store, records: *mut u64, whole: *mut i32) -> i32 {
    let store = unsafe { &mut *s };
    let (code, msg) = finish(catch_unwind(AssertUnwindSafe(|| {
        let (n, w) = store.verify()?;
        if whole.is_null() {
            if !w {
                return Err(Fail::Error("a snapshot is open, so redb could not check its own structure".into()));
            }
        } else {
            unsafe { *whole = w as i32 };
        }
        unsafe { *records = n };
        Ok(KHS_OK)
    })));
    // the closure (and its borrow of store) is done; record through the same reference
    if let Some(msg) = msg {
        record(&store.last_error, &msg);
    }
    code
}

/// prefixes: [u32 LE length][bytes] …; out: one byte per prefix, 1 when some
/// key starts with it.
///
/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_snap_exists(p: *mut Snapshot, table: *const u8, table_len: usize,
                                  prefixes: *const u8, prefixes_len: usize, out: *mut u8, n: usize) -> i32 {
    let snap = unsafe { &*p };
    guard_into(Some(&snap.last_error), || {
        let t = std::str::from_utf8(unsafe { slice(table, table_len) }).map_err(|_| Fail::BadArg("table".into()))?;
        let b = unsafe { slice(prefixes, prefixes_len) };
        let mut ps = Vec::with_capacity(n);
        let mut i = 0;
        while i < b.len() {
            let l = u32::from_le_bytes(b.get(i..i + 4).ok_or(Fail::BadArg("prefixes".into()))?.try_into().unwrap()) as usize;
            ps.push(b.get(i + 4..i + 4 + l).ok_or(Fail::BadArg("prefixes".into()))?);
            i += 4 + l;
        }
        if ps.len() != n { return Err(Fail::BadArg("prefix count".into())); }
        let found = snap.exists_many(t, &ps)?;
        unsafe { std::ptr::copy_nonoverlapping(found.as_ptr(), out, n) };
        Ok(KHS_OK)
    })
}

/// A snapshot of what is committed now; freed with khs_snapshot_close.
///
/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_snapshot(s: *mut Store, out: *mut *mut Snapshot) -> i32 {
    let store = unsafe { &*s };
    guard(Some(store), || {
        let snap = store.snapshot()?;
        unsafe { *out = Box::into_raw(Box::new(snap)) };
        Ok(KHS_OK)
    })
}

/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_snapshot_close(p: *mut Snapshot) {
    if !p.is_null() {
        let _ = catch_unwind(AssertUnwindSafe(|| unsafe { drop(Box::from_raw(p)) }));
    }
}

/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_snapshot_last_error(p: *const Snapshot) -> *const c_char {
    let snap = unsafe { &*p };
    error_slot(&snap.last_error).as_ptr()
}

/// Copy the text under the lock that guards it: at most `cap` bytes into
/// `out`, and the whole length is returned (more than `cap`: it was cut).
fn copy_error(slot: &Mutex<CString>, out: *mut u8, cap: usize) -> usize {
    let e = error_slot(slot);
    let b = e.as_bytes();
    let n = b.len().min(cap);
    if n > 0 {
        unsafe { std::ptr::copy_nonoverlapping(b.as_ptr(), out, n) };
    }
    b.len()
}

/// The last error of this store, copied into `out` (at most `cap` bytes)
/// while it is locked, so it may be called while other calls on the store
/// run on other threads.  The text's whole length is returned.
///
/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_last_error_into(s: *const Store, out: *mut u8, cap: usize) -> usize {
    copy_error(&unsafe { &*s }.last_error, out, cap)
}

/// [`khs_last_error_into`], for a snapshot.
///
/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_snapshot_last_error_into(p: *const Snapshot, out: *mut u8, cap: usize) -> usize {
    copy_error(&unsafe { &*p }.last_error, out, cap)
}

unsafe fn bound<'a>(p: *const u8, n: usize) -> Option<&'a [u8]> {
    if n == usize::MAX { None } else { Some(slice(p, n)) }
}

/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_snap_get(p: *mut Snapshot, table: *const u8, table_len: usize, key: *const u8, key_len: usize,
                               out: *mut *mut u8, out_len: *mut usize) -> i32 {
    let snap = unsafe { &*p };
    guard_into(Some(&snap.last_error), || {
        let t = std::str::from_utf8(unsafe { slice(table, table_len) }).map_err(|_| Fail::BadArg("table".into()))?;
        match snap.get(t, unsafe { slice(key, key_len) })? {
            Some(v) => { give(v, out, out_len); Ok(KHS_OK) }
            None => Ok(KHS_NOT_FOUND),
        }
    })
}

/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_snap_range(p: *mut Snapshot, table: *const u8, table_len: usize,
                                 lo: *const u8, lo_len: usize, hi: *const u8, hi_len: usize,
                                 reverse: i32, limit: u32, out: *mut *mut u8, out_len: *mut usize) -> i32 {
    let snap = unsafe { &*p };
    guard_into(Some(&snap.last_error), || {
        let t = std::str::from_utf8(unsafe { slice(table, table_len) }).map_err(|_| Fail::BadArg("table".into()))?;
        let buf = snap.range_packed(t, unsafe { bound(lo, lo_len) }, unsafe { bound(hi, hi_len) },
                                    reverse != 0, limit.max(1) as usize)?;
        give(buf, out, out_len);
        Ok(KHS_OK)
    })
}

/// # Safety
///
/// See the crate's Safety section.
#[no_mangle]
pub unsafe extern "C" fn khs_snap_count(p: *mut Snapshot, table: *const u8, table_len: usize,
                                 lo: *const u8, lo_len: usize, hi: *const u8, hi_len: usize,
                                 cap: u64, n: *mut u64) -> i32 {
    let snap = unsafe { &*p };
    guard_into(Some(&snap.last_error), || {
        let t = std::str::from_utf8(unsafe { slice(table, table_len) }).map_err(|_| Fail::BadArg("table".into()))?;
        let c = snap.count(t, unsafe { bound(lo, lo_len) }, unsafe { bound(hi, hi_len) }, cap.max(1))?;
        unsafe { *n = c };
        Ok(KHS_OK)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tmp(name: &str) -> String {
        let d = std::env::temp_dir().join(format!("khana-store-test-{name}-{}", std::process::id()));
        let _ = std::fs::remove_file(&d);
        d.to_string_lossy().into_owned()
    }

    fn put<'a>(k: &'a [u8], v: &'a [u8]) -> Op<'a> {
        Op { table: "ave", key: k, value: Some(v) }
    }

    #[test]
    fn cache_size_is_read_in_mib() {
        assert_eq!(cache_bytes(Some("64".into())), Some(64 << 20));
        assert_eq!(cache_bytes(Some(" 0 ".into())), Some(0));
        assert_eq!(cache_bytes(Some("lots".into())), None);
        assert_eq!(cache_bytes(Some(usize::MAX.to_string())), None);
        assert_eq!(cache_bytes(None), None);
    }

    #[test]
    fn a_reader_follows_a_shared_writer_and_cannot_write() {
        let path = tmp("shared");
        let w = Store::open_with(&path, Sharing::SharedWriter).unwrap();
        w.write(&[put(b"a", b"1")], false).unwrap();
        let r = Store::open_with(&path, Sharing::Reader).unwrap();
        assert_eq!(r.sharing(), Sharing::Reader);
        assert_eq!(r.get("ave", b"a").unwrap().as_deref(), Some(&b"1"[..]));
        // a snapshot keeps what it saw; a read after the next commit sees it
        let snap = r.snapshot().unwrap();
        w.write(&[put(b"b", b"2")], false).unwrap();   // made durable all the same: the reader sees it
        assert_eq!(r.get("ave", b"b").unwrap().as_deref(), Some(&b"2"[..]));
        assert_eq!(snap.get("ave", b"b").unwrap(), None);
        match r.write(&[put(b"c", b"3")], true) {
            Err(Fail::ReadOnly(_)) => {}
            other => panic!("a reader wrote: {other:?}"),
        }
        // a reader checks the records, not redb's structure (that check commits)
        let mut r = r;
        drop(snap);
        assert_eq!(r.verify().unwrap(), (2, false));
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn opens_that_rule_each_other_out_are_busy() {
        let path = tmp("busy");
        drop(Store::open(&path).unwrap());   // the file exists, closed
        let r = Store::open_with(&path, Sharing::Reader).unwrap();
        // an exclusive writer beside a reader: busy, not a plain error, so the host can say why
        match Store::open(&path) {
            Err(f @ Fail::Busy(_)) => assert_eq!(f.code(), KHS_BUSY),
            Err(f) => panic!("not busy: {f:?}"),
            Ok(_) => panic!("an exclusive writer opened beside a reader"),
        }
        // a shared writer beside it is fine
        let w = Store::open_with(&path, Sharing::SharedWriter).unwrap();
        w.write(&[put(b"k", b"v")], false).unwrap();
        assert_eq!(r.get("ave", b"k").unwrap().as_deref(), Some(&b"v"[..]));
        drop(r);
        drop(w);
        // and a reader beside an exclusive writer is busy
        let x = Store::open(&path).unwrap();
        assert!(matches!(Store::open_with(&path, Sharing::Reader), Err(Fail::Busy(_))));
        drop(x);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn a_reader_does_not_make_a_file() {
        let path = tmp("nofile");
        assert!(Store::open_with(&path, Sharing::Reader).is_err());
        assert!(!std::path::Path::new(&path).exists());
    }

    #[cfg(unix)]
    #[test]
    fn a_reader_tells_when_another_file_is_put_at_its_path() {
        let path = tmp("swap");
        let fresh = tmp("swap-fresh");
        let w = Store::open_with(&path, Sharing::SharedWriter).unwrap();
        w.write(&[put(b"old", b"1")], true).unwrap();
        let r = Store::open_with(&path, Sharing::Reader).unwrap();
        assert!(!r.replaced());
        drop(w);
        // a khana made again beside it, then swapped in (as a rebuild does)
        let w2 = Store::open_with(&fresh, Sharing::SharedWriter).unwrap();
        w2.write(&[put(b"new", b"2")], true).unwrap();
        drop(w2);
        std::fs::rename(&fresh, &path).unwrap();
        assert!(r.replaced());
        // the old one is still read, as it was, until the reader lets it go
        assert_eq!(r.get("ave", b"old").unwrap().as_deref(), Some(&b"1"[..]));
        drop(r);
        let r2 = Store::open_with(&path, Sharing::Reader).unwrap();
        assert!(!r2.replaced());
        assert_eq!(r2.get("ave", b"new").unwrap().as_deref(), Some(&b"2"[..]));
        drop(r2);
        let _ = std::fs::remove_file(&path);
    }

    /// The test binary run again as another process: a reader of KHS_CHILD_READ that waits for KHS_CHILD_WANT
    /// records to be committed, then says how many it saw.
    #[test]
    fn child_reader() {
        let (Ok(path), Ok(want)) = (std::env::var("KHS_CHILD_READ"), std::env::var("KHS_CHILD_WANT")) else { return };
        let want: u64 = want.parse().unwrap();
        let r = Store::open_with(&path, Sharing::Reader).unwrap();
        let t0 = std::time::Instant::now();
        loop {
            let n = r.snapshot().unwrap().count("ave", None, None, u64::MAX).unwrap();
            if n >= want || t0.elapsed().as_secs() > 20 {
                println!("KHS_CHILD_SAW {n}");
                return;
            }
            std::thread::sleep(std::time::Duration::from_millis(2));
        }
    }

    #[test]
    fn a_reader_in_another_process_follows_the_writer() {
        let path = tmp("process");
        let w = Store::open_with(&path, Sharing::SharedWriter).unwrap();
        w.write(&[put(b"\x00\x00", b"x")], false).unwrap();
        let child = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "tests::child_reader", "--nocapture", "--test-threads=1"])
            .env("KHS_CHILD_READ", &path)
            .env("KHS_CHILD_WANT", "200")
            .stdout(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        // the child opens while this process writes
        for i in 1u16..200 {
            w.write(&[put(&i.to_be_bytes(), b"x")], false).unwrap();
        }
        let out = child.wait_with_output().unwrap();
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(out.status.success(), "{text}");
        assert!(text.contains("KHS_CHILD_SAW 200"), "{text}");
        drop(w);
        let _ = std::fs::remove_file(&path);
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
        assert_eq!(s.verify().unwrap(), (99, true));
        let snap = s.snapshot().unwrap();
        assert_eq!(s.verify().unwrap(), (99, false), "with a snapshot open, the records only");
        drop(snap);
        drop(s);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn a_table_that_is_gone_is_caught_by_verify() {
        let path = tmp("gone");
        let mut s = Store::open(&path).unwrap();
        s.write(&[Op { table: "ave", key: b"k", value: Some(b"v") }], false).unwrap();
        assert_eq!(s.verify().unwrap(), (1, true));
        // damage of the catalog: the table goes, its digest stays
        let Db::Writer(db) = &s.db else { unreachable!() };
        let tx = db.begin_write().unwrap();
        let def: TableDefinition<&[u8], &[u8]> = TableDefinition::new("ave");
        assert!(tx.delete_table(def).unwrap());
        tx.commit().unwrap();
        assert!(matches!(s.verify(), Err(Fail::Corrupted(_))));
        drop(s);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn exists_many_finds_prefixes() {
        let path = tmp("exists");
        let s = Store::open(&path).unwrap();
        s.write(&[Op { table: "ave", key: b"ab1", value: Some(b"") }], false).unwrap();
        let snap = s.snapshot().unwrap();
        assert_eq!(snap.exists_many("ave", &[b"ab", b"ac", b"a"]).unwrap(), vec![1, 0, 1]);
        drop(snap);
        drop(s);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn the_error_text_is_copied_under_its_lock() {
        let p = std::ffi::CString::new(tmp("errinto")).unwrap();
        unsafe {
            let (mut s, mut rep) = (std::ptr::null_mut(), 0i32);
            assert_eq!(khs_open(p.as_ptr(), &mut s, &mut rep, std::ptr::null_mut(), 0), KHS_OK);
            // a write whose ops do not parse fails, and says why
            let bad = [9u8];
            assert_ne!(khs_write(s, bad.as_ptr(), bad.len(), 0), KHS_OK);
            let whole = CStr::from_ptr(khs_last_error(s)).to_bytes().to_vec();
            assert!(!whole.is_empty());
            let mut out = vec![0u8; 256];
            assert_eq!(khs_last_error_into(s, out.as_mut_ptr(), out.len()), whole.len());
            assert_eq!(&out[..whole.len()], &whole[..]);
            // cut to what fits, and the whole length still said
            let mut small = [0u8; 3];
            assert_eq!(khs_last_error_into(s, small.as_mut_ptr(), small.len()), whole.len());
            assert_eq!(&small[..], &whole[..3]);
            assert_eq!(khs_last_error_into(s, std::ptr::null_mut(), 0), whole.len());
            // a poisoned slot still records and gives its text
            let st = &*s;
            let _ = std::panic::catch_unwind(AssertUnwindSafe(|| {
                let _held = st.last_error.lock().unwrap();
                panic!("poison the slot");
            }));
            assert!(st.last_error.is_poisoned());
            assert_ne!(khs_write(s, bad.as_ptr(), bad.len(), 0), KHS_OK);
            assert_eq!(khs_last_error_into(s, out.as_mut_ptr(), out.len()), whole.len());
            assert_eq!(&out[..whole.len()], &whole[..]);
            assert!(!khs_last_error(s).is_null());
            khs_close(s);
        }
    }

    #[test]
    fn a_snapshot_outlives_its_store() {
        let p = std::ffi::CString::new(tmp("outlive")).unwrap();
        unsafe {
        let open = || {
            let (mut s, mut rep) = (std::ptr::null_mut(), 0i32);
            assert_eq!(khs_open(p.as_ptr(), &mut s, &mut rep, std::ptr::null_mut(), 0), KHS_OK);
            s
        };
        let s = open();
        let mut snap: *mut Snapshot = std::ptr::null_mut();
        assert_eq!(khs_snapshot(s, &mut snap), KHS_OK);
        khs_close(s);
        khs_snapshot_close(snap);
        // and the file opens again afterwards
        let s = open();
        let (mut n, mut w) = (0u64, 0i32);
        assert_eq!(khs_verify2(s, &mut n, &mut w), KHS_OK);
        assert_eq!(w, 1);
        assert_eq!(khs_verify(s, &mut n), KHS_OK);
        let mut snap: *mut Snapshot = std::ptr::null_mut();
        assert_eq!(khs_snapshot(s, &mut snap), KHS_OK);
        // the first form refuses a partial check; the second says it was partial
        assert_eq!(khs_verify(s, &mut n), KHS_ERROR);
        assert_eq!(khs_verify2(s, &mut n, &mut w), KHS_OK);
        assert_eq!(w, 0);
        khs_snapshot_close(snap);
        khs_close(s);
        }
    }

    #[test]
    fn a_snapshot_keeps_what_it_saw() {
        let path = tmp("snap");
        let s = Store::open(&path).unwrap();
        s.write(&[Op { table: "eav", key: b"a", value: Some(b"1") }], false).unwrap();
        let snap = s.snapshot().unwrap();
        s.write(&[Op { table: "eav", key: b"b", value: Some(b"2") }, Op { table: "eav", key: b"a", value: None }], false).unwrap();
        assert_eq!(snap.get("eav", b"a").unwrap().as_deref(), Some(&b"1"[..]));
        assert_eq!(snap.get("eav", b"b").unwrap(), None);
        assert_eq!(snap.count("eav", None, None, 100).unwrap(), 1);
        assert_eq!(s.snapshot().unwrap().count("eav", None, None, 100).unwrap(), 1);
        assert_eq!(snap.get("nothing", b"a").unwrap(), None);
        drop(snap);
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
