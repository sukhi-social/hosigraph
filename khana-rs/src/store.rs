//! One khana file on redb.  A transaction is one redb write transaction: it reads what it has written,
//! and dropping it on an error leaves the file as it was.
//!
//!   eav   e (8 bytes) · attribute · 00 · value  ->  the value as EDN
//!   ave   attribute · 00 · value · e (8 bytes)  ->  the value as EDN

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::RwLock;

use redb::{Builder, Database, Durability, ReadableDatabase, ReadableTable, ReadableTableMetadata, Table, TableDefinition};

use crate::edn::{self, Value};
use crate::query;

const EAV: TableDefinition<&[u8], &str> = TableDefinition::new("eav");
const AVE: TableDefinition<&[u8], &str> = TableDefinition::new("ave");
/// attribute · 00 · e · value, only for `leapfrog`: made again from `ave` at open, as a build without it does not
/// keep it
#[cfg(feature = "leapfrog")]
const AEV: TableDefinition<&[u8], &str> = TableDefinition::new("aev");
const META: TableDefinition<&str, &str> = TableDefinition::new("meta");

fn fail<E: std::fmt::Display>(e: E) -> String {
    e.to_string()
}

#[derive(Default, Clone)]
pub struct Attr {
    many: bool,
    is_ref: bool,
    unique: bool,
    component: bool,
    tuple: Vec<String>,
}

impl Attr {
    pub fn unique(&self) -> bool {
        self.unique
    }
    pub fn many(&self) -> bool {
        self.many
    }
    pub fn is_ref(&self) -> bool {
        self.is_ref
    }
    pub fn component(&self) -> bool {
        self.component
    }
}

pub type Schema = BTreeMap<String, Attr>;

fn attributes(schema: &Value) -> Result<Schema, String> {
    let Value::Map(m) = schema else { return Err("a schema is a map".into()) };
    let mut out = Schema::new();
    for (name, props) in m {
        attribute_name(name.keyword()?)?;
        let is = |k: &str, v: &str| props.get(k) == Some(&edn::kw(v));
        let tuple = match props.get("db/tupleAttrs") {
            Some(parts) => parts.items()?.iter().map(|p| p.keyword().map(str::to_string)).collect::<Result<_, _>>()?,
            None => Vec::new(),
        };
        out.insert(
            name.keyword()?.to_string(),
            Attr {
                many: is("db/cardinality", "db.cardinality/many"),
                is_ref: is("db/valueType", "db.type/ref"),
                unique: props.get("db/unique").is_some_and(|v| *v != Value::Nil),
                component: props.get("db/isComponent") == Some(&Value::Bool(true)),
                tuple,
            },
        );
    }
    Ok(out)
}

// ---------------------------------------------------------------- keys

/// In a key the attribute ends at the first 00 byte, so it cannot hold one (khana-rkt can).
pub fn attribute_name(a: &str) -> Result<(), String> {
    if a.contains('\0') {
        return Err("not implemented: a NUL in an attribute".into());
    }
    Ok(())
}

fn text(s: &str, out: &mut Vec<u8>) {
    for &b in s.as_bytes() {
        out.push(b);
        if b == 0 {
            out.push(0xff);
        }
    }
    out.extend([0, 1]);
}

/// Prefix-free bytes of a value: equal values, equal bytes.  (Ints and strings also sort as the values do.)
fn value_bytes(v: &Value, out: &mut Vec<u8>) -> Result<(), String> {
    match v {
        Value::Nil => out.push(0),
        Value::Bool(b) => out.extend([1, *b as u8]),
        // one place for each number, then its kind (khana/codec.rkt): long, double, -0.0
        Value::Int(_) | Value::Float(_) => {
            let (near, rest) = v.number().expect("a number");
            out.push(2);
            out.extend(near.to_be_bytes());
            out.extend(rest.to_be_bytes());
            out.push(match v {
                Value::Int(_) => 0,
                Value::Float(d) if d.0 == 0.0 && d.0.is_sign_negative() => 2,
                _ => 1,
            });
        }
        Value::Str(s) => {
            out.push(4);
            text(s, out);
        }
        Value::Kw(s) => {
            out.push(5);
            text(s, out);
        }
        Value::Uuid(s) => {
            out.push(7);
            text(s, out);
        }
        Value::Vector(xs) => {
            out.push(9);
            for x in xs {
                out.push(1);
                value_bytes(x, out)?;
            }
            out.push(0);
        }
        other => return Err(format!("not implemented: {} as a value", edn::write(other))),
    }
    Ok(())
}

pub fn eid(e: i64) -> [u8; 8] {
    ((e as u64) ^ (1 << 63)).to_be_bytes()
}

pub fn trailing_eid(key: &[u8]) -> i64 {
    un_eid(&key[key.len() - 8..])
}

pub fn un_eid(b: &[u8]) -> i64 {
    (u64::from_be_bytes(b.try_into().expect("8 bytes")) ^ (1 << 63)) as i64
}

/// The bytes a value has in a key.
#[cfg(feature = "leapfrog")]
pub fn value_key(v: &Value) -> Result<Vec<u8>, String> {
    let mut k = Vec::new();
    value_bytes(v, &mut k)?;
    Ok(k)
}

/// The `aev` key of an `ave` key.
#[cfg(feature = "leapfrog")]
fn aev_key(ave: &[u8]) -> Result<Vec<u8>, String> {
    let value = ave.iter().position(|&b| b == 0).ok_or("a broken key")? + 1;
    let e = ave.len() - 8;
    Ok([&ave[..value], &ave[e..], &ave[value..e]].concat())
}

pub fn av_prefix(a: &str, v: &Value) -> Result<Vec<u8>, String> {
    attribute_name(a)?;
    let mut k = a.as_bytes().to_vec();
    k.push(0);
    value_bytes(v, &mut k)?;
    Ok(k)
}

/// What the keys of every value that compares equal to `v` start with: a number without its kind (1 and 1.0).
/// Ranges are bounded by it (khana/codec.rkt `value-range-prefix`).
pub fn bound_prefix(a: &str, v: &Value) -> Result<Vec<u8>, String> {
    let mut k = av_prefix(a, v)?;
    if v.number().is_some() {
        k.pop();
    }
    Ok(k)
}

/// The least key above every key that starts with `p`.
pub fn after(p: &[u8]) -> Vec<u8> {
    let mut end = p.to_vec();
    while end.last() == Some(&0xff) {
        end.pop();
    }
    if let Some(last) = end.last_mut() {
        *last += 1;
    }
    end
}

// ---------------------------------------------------------------- reads

type Datom = (i64, String, Value);

fn by_datom(x: &Datom, y: &Datom) -> std::cmp::Ordering {
    (x.0, &x.1).cmp(&(y.0, &y.1)).then_with(|| x.2.compare(&y.2)).then_with(|| x.2.cmp(&y.2))
}

fn datom(key: &[u8], value: &str) -> Result<Datom, String> {
    let rest = &key[8..];
    let nul = rest.iter().position(|&b| b == 0).ok_or("a broken key")?;
    Ok((un_eid(&key[..8]), String::from_utf8(rest[..nul].to_vec()).map_err(fail)?, edn::stored(value)?))
}

/// The datoms of the entities `lo..=hi`, in (entity, attribute, value) order.
pub(crate) fn datoms(eav: &impl ReadableTable<&'static [u8], &'static str>, lo: i64, hi: i64) -> Result<Vec<Datom>, String> {
    let mut out = Vec::new();
    if lo > hi {
        return Ok(out);
    }
    let from = eid(lo).to_vec();
    // past the greatest id there is nothing to stop before (its bytes are all ones, so no key follows them all)
    let to = hi.checked_add(1).map(|next| eid(next).to_vec());
    let rows = match &to {
        Some(to) => eav.range(from.as_slice()..to.as_slice()),
        None => eav.range(from.as_slice()..),
    };
    for row in rows.map_err(fail)? {
        let (k, v) = row.map_err(fail)?;
        out.push(datom(k.value(), v.value())?);
    }
    out.sort_by(by_datom);
    Ok(out)
}

/// The entities that have `v` for `a`, smallest first.
pub fn holders(ave: &impl ReadableTable<&'static [u8], &'static str>, a: &str, v: &Value) -> Result<Vec<i64>, String> {
    let from = av_prefix(a, v)?;
    let to = after(&from);
    let mut out = Vec::new();
    for row in ave.range(from.as_slice()..to.as_slice()).map_err(fail)? {
        let (k, _) = row.map_err(fail)?;
        let k = k.value();
        out.push(trailing_eid(k));
    }
    Ok(out)
}

/// The attributes an entity has.
pub fn attributes_of(eav: &impl ReadableTable<&'static [u8], &'static str>, e: i64) -> Result<Vec<String>, String> {
    let mut out: Vec<String> = datoms(eav, e, e)?.into_iter().map(|d| d.1).collect();
    out.dedup();
    Ok(out)
}

pub fn values_of(eav: &impl ReadableTable<&'static [u8], &'static str>, e: i64, a: &str) -> Result<Vec<Value>, String> {
    if attribute_name(a).is_err() {
        return Ok(Vec::new()); // none can have been written
    }
    let mut from = eid(e).to_vec();
    from.extend(a.as_bytes());
    from.push(0);
    let to = after(&from);
    let mut out = Vec::new();
    for row in eav.range(from.as_slice()..to.as_slice()).map_err(fail)? {
        out.push(edn::stored(row.map_err(fail)?.1.value())?);
    }
    out.sort();
    Ok(out)
}

/// Whether the entity has the value, by its one key.
pub fn has(eav: &impl ReadableTable<&'static [u8], &'static str>, e: i64, a: &str, v: &Value) -> Result<bool, String> {
    let mut key = eid(e).to_vec();
    match av_prefix(a, v) {
        Ok(av) => key.extend(av),
        // what the index cannot hold, no entity has
        Err(_) => return Ok(false),
    }
    Ok(eav.get(key.as_slice()).map_err(fail)?.is_some())
}

/// The entity's values of `a` whose keys lie in `from..to`, a range of the `ave` table of `a`.
pub fn values_in(
    eav: &impl ReadableTable<&'static [u8], &'static str>,
    e: i64,
    a: &str,
    from: &[u8],
    to: &[u8],
) -> Result<Vec<Value>, String> {
    let mut prefix = eid(e).to_vec();
    prefix.extend(a.as_bytes());
    prefix.push(0);
    let bytes = a.len() + 1;
    let low = [prefix.as_slice(), from.get(bytes..).unwrap_or_default()].concat();
    // the end of every value of `a` is past them all and does not start as they do
    let high = match to.get(..bytes) {
        Some(start) if start == &prefix[8..] => [prefix.as_slice(), &to[bytes..]].concat(),
        _ => after(&prefix),
    };
    let mut out = Vec::new();
    if low < high {
        for row in eav.range(low.as_slice()..high.as_slice()).map_err(fail)? {
            out.push(edn::stored(row.map_err(fail)?.1.value())?);
        }
    }
    out.sort();
    Ok(out)
}

/// A value of `a` that two entities have.
fn first_duplicate(ave: &impl ReadableTable<&'static [u8], &'static str>, a: &str) -> Result<Option<String>, String> {
    let mut from = a.as_bytes().to_vec();
    from.push(0);
    let to = after(&from);
    let mut last: Option<Vec<u8>> = None;
    for row in ave.range(from.as_slice()..to.as_slice()).map_err(fail)? {
        let (k, v) = row.map_err(fail)?;
        let value = k.value()[..k.value().len() - 8].to_vec();
        if last.as_ref() == Some(&value) {
            return Ok(Some(v.value().to_string()));
        }
        last = Some(value);
    }
    Ok(None)
}

// ---------------------------------------------------------------- writes

struct Tx<'t> {
    schema: &'t Schema,
    eav: Table<'t, &'static [u8], &'static str>,
    ave: Table<'t, &'static [u8], &'static str>,
    #[cfg(feature = "leapfrog")]
    aev: Table<'t, &'static [u8], &'static str>,
    touched: BTreeSet<i64>,
    /// datoms added and retracted
    changes: u64,
}

impl Tx<'_> {
    fn attr(&self, a: &str) -> Attr {
        self.schema.get(a).cloned().unwrap_or_default()
    }

    fn values(&self, e: i64, a: &str) -> Result<Vec<Value>, String> {
        values_of(&self.eav, e, a)
    }

    fn keys(e: i64, a: &str, v: &Value) -> Result<(Vec<u8>, Vec<u8>), String> {
        let mut eav = eid(e).to_vec();
        let mut ave = av_prefix(a, v)?;
        eav.extend(&ave);
        ave.extend(eid(e));
        Ok((eav, ave))
    }

    fn retract(&mut self, e: i64, a: &str, v: &Value) -> Result<(), String> {
        let (eav, ave) = Self::keys(e, a, v)?;
        self.eav.remove(eav.as_slice()).map_err(fail)?;
        self.ave.remove(ave.as_slice()).map_err(fail)?;
        #[cfg(feature = "leapfrog")]
        self.aev.remove(aev_key(&ave)?.as_slice()).map_err(fail)?;
        self.touched.insert(e);
        self.changes += 1;
        Ok(())
    }

    fn add(&mut self, e: i64, a: &str, v: &Value) -> Result<(), String> {
        let attr = self.attr(a);
        if attr.unique {
            if let Some(holder) = holders(&self.ave, a, v)?.into_iter().find(|&h| h != e) {
                // the words hosigraph reads (khana/hosi.rkt)
                return Err(format!(
                    "Cannot add #datalevin/Datom [{e} {} {}] because of unique constraint: {holder}",
                    edn::write(&edn::kw(a)),
                    edn::write(v)
                ));
            }
        }
        if !attr.many {
            for old in self.values(e, a)? {
                if old != *v {
                    self.retract(e, a, &old)?;
                }
            }
        }
        let (eav, ave) = Self::keys(e, a, v)?;
        self.eav.insert(eav.as_slice(), edn::write(v).as_str()).map_err(fail)?;
        self.ave.insert(ave.as_slice(), edn::write(v).as_str()).map_err(fail)?;
        #[cfg(feature = "leapfrog")]
        self.aev.insert(aev_key(&ave)?.as_slice(), edn::write(v).as_str()).map_err(fail)?;
        self.touched.insert(e);
        self.changes += 1;
        Ok(())
    }

    /// `[:db/add e a v]` or `[:db/retract e a v]`.
    fn op(&mut self, op: &Value) -> Result<(), String> {
        let [kind, e, a, v] = op.items()? else {
            return Err(format!("not implemented: {}", edn::write(op)));
        };
        let (e, a) = (e.int()?, a.keyword()?.to_string());
        if e <= 0 {
            return Err("not implemented: tempids".into());
        }
        if matches!(v, Value::Map(_)) || (self.attr(&a).is_ref && !matches!(v, Value::Int(n) if *n > 0)) {
            return Err(format!("not implemented: {} as the value of {a}", edn::write(v)));
        }
        match kind.keyword()? {
            "db/add" => self.add(e, &a, v),
            "db/retract" => self.retract(e, &a, v),
            other => Err(format!("not implemented: :{other}")),
        }
    }

    /// Composite tuples follow their parts.
    fn tuples(&mut self) -> Result<(), String> {
        let tuples: Vec<(String, Vec<String>)> =
            self.schema.iter().filter(|(_, p)| !p.tuple.is_empty()).map(|(a, p)| (a.clone(), p.tuple.clone())).collect();
        for e in self.touched.clone() {
            for (a, parts) in &tuples {
                let mut t = Vec::new();
                for part in parts {
                    t.push(self.values(e, part)?.into_iter().next().unwrap_or(Value::Nil));
                }
                let now = self.values(e, a)?;
                if t.iter().all(|v| *v == Value::Nil) {
                    for v in now {
                        self.retract(e, a, &v)?;
                    }
                } else {
                    let t = Value::Vector(t);
                    if now != [t.clone()] {
                        self.add(e, a, &t)?;
                    }
                }
            }
        }
        Ok(())
    }
}

// ---------------------------------------------------------------- the file

/// Ordinary writes do not fsync, as khana-rkt's do not; every so many, one does, or redb could never reuse the
/// pages the earlier ones freed.
const SYNC_EVERY: u32 = 1_000;

/// The bytes of KHANA_CACHE_MB, redb's page cache of each file opened (redb's own default is 1 GiB), as khana-rkt
/// reads it.  None (keep the default) when it is not set or is not a number of MiB that fits.
fn cache_bytes(mb: Option<String>) -> Option<usize> {
    mb?.trim().parse::<usize>().ok()?.checked_mul(1 << 20)
}

fn create(path: &str) -> Result<Database, String> {
    let mut b = Builder::new();
    if let Some(bytes) = cache_bytes(std::env::var("KHANA_CACHE_MB").ok()) {
        b.set_cache_size(bytes);
    }
    b.create(path).map_err(fail)
}

pub struct Store {
    db: Database,
    /// The one the file keeps now: every handle on the file writes and reads under it.
    schema: RwLock<Schema>,
    writes: AtomicU32,
    stats: crate::stats::Stats,
    #[cfg(feature = "sara-plan")]
    learned: crate::learn::Learned,
}

impl Store {
    /// The schema given is laid over the one the file keeps.
    pub fn open(path: &str, schema: &str, ids: &str) -> Result<Store, String> {
        let db = create(path)?;
        let store = Store {
            db,
            schema: Default::default(),
            writes: AtomicU32::new(0),
            stats: Default::default(),
            #[cfg(feature = "sara-plan")]
            learned: Default::default(),
        };
        store.widen(schema, ids)?;
        #[cfg(feature = "leapfrog")]
        store.index_entities()?;
        Ok(store)
    }

    #[cfg(feature = "leapfrog")]
    fn index_entities(&self) -> Result<(), String> {
        let w = self.db.begin_write().map_err(fail)?;
        {
            w.delete_table(AEV).map_err(fail)?;
            let mut aev = w.open_table(AEV).map_err(fail)?;
            for row in w.open_table(AVE).map_err(fail)?.iter().map_err(fail)? {
                let (k, v) = row.map_err(fail)?;
                aev.insert(aev_key(k.value())?.as_slice(), v.value()).map_err(fail)?;
            }
        }
        w.commit().map_err(fail)
    }

    /// Another opening of a file that is open: its schema is laid over the one kept.
    pub fn widen(&self, schema: &str, ids: &str) -> Result<(), String> {
        if ids != "long" && !ids.is_empty() {
            return Err(format!("not implemented: {ids} ids"));
        }
        let w = self.db.begin_write().map_err(fail)?;
        let merged;
        {
            w.open_table(EAV).map_err(fail)?;
            w.open_table(AVE).map_err(fail)?;
            let mut meta = w.open_table(META).map_err(fail)?;
            let kept = match meta.get("schema").map_err(fail)? {
                Some(s) => edn::read(s.value())?,
                None => Value::Map(Vec::new()),
            };
            let mut all: BTreeMap<Value, Value> = match kept {
                Value::Map(m) => m.into_iter().collect(),
                _ => return Err("the file's schema is not a map".into()),
            };
            let before = attributes(&Value::Map(all.clone().into_iter().collect()))?;
            if !schema.is_empty() {
                match edn::read(schema)? {
                    Value::Map(m) => all.extend(m),
                    _ => return Err("a schema is a map".into()),
                }
            }
            merged = Value::Map(all.into_iter().collect());
            // an attribute made unique now must not have a value two entities share
            let ave = w.open_table(AVE).map_err(fail)?;
            for (a, p) in attributes(&merged)? {
                if p.unique && !before.get(&a).is_some_and(Attr::unique) {
                    if let Some(v) = first_duplicate(&ave, &a)? {
                        return Err(format!("{} cannot be made unique: more than one entity has {v}", edn::write(&edn::kw(&a))));
                    }
                }
            }
            meta.insert("schema", edn::write(&merged).as_str()).map_err(fail)?;
        }
        let now = attributes(&merged)?;
        // held over the commit: the next write, which may start as soon as that is done, must see the new one
        let mut held = self.schema.write().unwrap_or_else(|e| e.into_inner());
        w.commit().map_err(fail)?;
        *held = now;
        Ok(())
    }

    fn write<T>(&self, work: impl FnOnce(&mut Tx) -> Result<T, String>) -> Result<T, String> {
        let mut w = self.db.begin_write().map_err(fail)?;
        if self.writes.fetch_add(1, Ordering::Relaxed) % SYNC_EVERY != SYNC_EVERY - 1 {
            w.set_durability(Durability::None).map_err(fail)?;
        }
        let schema = self.schema();
        let answer;
        {
            let mut tx = Tx {
                schema: &schema,
                eav: w.open_table(EAV).map_err(fail)?,
                ave: w.open_table(AVE).map_err(fail)?,
                #[cfg(feature = "leapfrog")]
                aev: w.open_table(AEV).map_err(fail)?,
                touched: BTreeSet::new(),
                changes: 0,
            };
            answer = work(&mut tx)?;
            tx.tuples()?;
            self.stats.wrote(tx.changes);
        }
        w.commit().map_err(fail)?;
        Ok(answer)
    }

    fn schema(&self) -> std::sync::RwLockReadGuard<'_, Schema> {
        self.schema.read().unwrap_or_else(|e| e.into_inner())
    }

    /// The attributes of the schema the file keeps.
    pub fn attrs(&self) -> Vec<Value> {
        self.schema().keys().map(|a| edn::kw(a)).collect()
    }

    /// One durable commit, which keeps the ones before it too.
    pub fn sync(&self) -> Result<(), String> {
        self.db.begin_write().map_err(fail)?.commit().map_err(fail)
    }

    pub fn transact(&self, ops: &[Value]) -> Result<(), String> {
        self.write(|tx| ops.iter().try_for_each(|op| tx.op(op)))
    }

    /// Every datom of the entities in the ranges goes (a tuple follows its parts), with `extra`, in one step.
    pub fn retract_ranges(&self, ranges: &[Value], extra: Option<&Value>) -> Result<usize, String> {
        self.write(|tx| {
            let mut gone = Vec::new();
            for r in ranges {
                let [lo, hi] = r.items()? else { return Err("a range is [lo hi]".into()) };
                gone.extend(datoms(&tx.eav, lo.int()?, hi.int()?)?);
            }
            gone.retain(|(_, a, _)| tx.attr(a).tuple.is_empty());
            for (e, a, v) in &gone {
                tx.retract(*e, a, v)?;
            }
            if let Some(op) = extra {
                tx.op(op)?;
            }
            Ok(gone.len())
        })
    }

    /// Make the tuples of the next `n` entities from `lo` on out of their parts: for a tuple the schema has and the
    /// file does not.  Answers where to go on from, `None` when there is nothing left.
    pub fn backfill_tuples(&self, lo: i64, n: usize) -> Result<Option<i64>, String> {
        self.write(|tx| {
            for row in tx.eav.range(eid(lo).as_slice()..).map_err(fail)? {
                let e = un_eid(&row.map_err(fail)?.0.value()[..8]);
                if !tx.touched.contains(&e) {
                    if tx.touched.len() == n {
                        return Ok(Some(e));
                    }
                    tx.touched.insert(e);
                }
            }
            Ok(None)
        })
    }

    /// `[[a v] …]` for each entity asked, in that order.
    pub fn entities(&self, es: &[Value]) -> Result<Vec<Value>, String> {
        let r = self.db.begin_read().map_err(fail)?;
        let eav = r.open_table(EAV).map_err(fail)?;
        es.iter()
            .map(|e| {
                let rows = match e {
                    Value::Int(e) => datoms(&eav, *e, *e)?,
                    _ => Vec::new(),
                };
                Ok(Value::Vector(rows.into_iter().map(|(_, a, v)| Value::Vector(vec![Value::Kw(a), v])).collect()))
            })
            .collect()
    }

    /// `[[v e|nil] …]`
    pub fn lookup(&self, a: &str, vs: &[Value]) -> Result<Vec<Value>, String> {
        let r = self.db.begin_read().map_err(fail)?;
        let ave = r.open_table(AVE).map_err(fail)?;
        vs.iter()
            .map(|v| {
                let e = holders(&ave, a, v)?.first().map_or(Value::Nil, |&e| Value::Int(e));
                Ok(Value::Vector(vec![v.clone(), e]))
            })
            .collect()
    }

    /// Each `[query inputs]` on one snapshot.
    pub fn query_many(&self, qs: &[Value]) -> Result<Vec<Value>, String> {
        let r = self.db.begin_read().map_err(fail)?;
        let eav = r.open_table(EAV).map_err(fail)?;
        let ave = r.open_table(AVE).map_err(fail)?;
        let schema = self.schema();
        #[cfg(feature = "leapfrog")]
        let aev = r.open_table(AEV).map_err(fail)?;
        qs.iter()
            .map(|q| {
                let [Value::Str(text), inputs] = q.items()? else { return Err("a query is [text inputs]".into()) };
                query::query(
                    &schema,
                    &eav,
                    &ave,
                    #[cfg(feature = "leapfrog")]
                    &aev,
                    &self.stats,
                    text,
                    inputs.items()?,
                    #[cfg(feature = "sara-plan")]
                    &self.learned,
                )
            })
            .collect()
    }

    /// The newest `n` of the tuples `[key order]` of `a` for these keys: the largest order first, then the
    /// largest entity; after `[order entity]` when a cursor is given.
    pub fn highest_in(&self, a: &str, keys: &[Value], cursor: Option<&Value>, n: usize) -> Result<Vec<Value>, String> {
        attribute_name(a)?;
        let r = self.db.begin_read().map_err(fail)?;
        let ave = r.open_table(AVE).map_err(fail)?;
        let cursor = match cursor {
            Some(c) => match c.items()? {
                [v, e] => Some((v, e.int()?)),
                _ => return Err("a cursor is [order entity]".into()),
            },
            None => None,
        };
        let mut found: Vec<(Value, i64, &Value)> = Vec::new();
        for key in keys.iter().collect::<BTreeSet<_>>() {
            // every key of the index that starts `[key …`
            let mut from = a.as_bytes().to_vec();
            from.extend([0, 9, 1]);
            value_bytes(key, &mut from)?;
            from.push(1);
            let to = match cursor {
                Some((v, _)) => {
                    let mut to = from.clone();
                    // the bound is a whole tuple, so it keeps the kind: after [k 1] comes no [k 1.0]
                    value_bytes(v, &mut to)?;
                    after(&to)
                }
                // khana-rkt starts from the greatest long, so a greater double is not seen
                None => {
                    let mut to = from.clone();
                    value_bytes(&Value::Int(i64::MAX), &mut to)?;
                    after(&to)
                }
            };
            let mut taken = 0;
            for row in ave.range(from.as_slice()..to.as_slice()).map_err(fail)?.rev() {
                if taken == n {
                    break;
                }
                let (k, v) = row.map_err(fail)?;
                let Value::Vector(tuple) = edn::read(v.value())? else { return Err("not a tuple".into()) };
                match tuple.get(1) {
                    // a half-made tuple sorts below every number: the end of the run
                    Some(Value::Nil) => break,
                    Some(order) if order.number().is_some() => {
                        let e = trailing_eid(k.value());
                        // at the cursor's value, not yet past it
                        if cursor.is_some_and(|(v, ce)| order == v && e >= ce) {
                            continue;
                        }
                        found.push((order.clone(), e, key));
                        taken += 1;
                    }
                    _ => return Err("not implemented: a tuple whose order is not a number".into()),
                }
            }
        }
        found.sort_by(|x, y| y.0.compare(&x.0).then(y.1.cmp(&x.1)));
        Ok(found
            .into_iter()
            .take(n)
            .map(|(order, e, key)| {
                let tuple = Value::Vector(vec![key.clone(), order]);
                Value::Vector(vec![Value::Int(e), edn::kw(a), tuple])
            })
            .collect())
    }

    /// How many datoms there are.
    pub fn count(&self) -> Result<u64, String> {
        let r = self.db.begin_read().map_err(fail)?;
        r.open_table(EAV).map_err(fail)?.len().map_err(fail)
    }

    /// `[[[a v] …] n]`: an entity and the count, on one snapshot.
    pub fn entity_and_count(&self, e: &Value) -> Result<Value, String> {
        let r = self.db.begin_read().map_err(fail)?;
        let eav = r.open_table(EAV).map_err(fail)?;
        let rows = match e {
            Value::Int(e) => datoms(&eav, *e, *e)?,
            _ => Vec::new(),
        };
        let rows = rows.into_iter().map(|(_, a, v)| Value::Vector(vec![Value::Kw(a), v])).collect();
        Ok(Value::Vector(vec![Value::Vector(rows), Value::Int(eav.len().map_err(fail)? as i64)]))
    }

    /// Every datom, in (entity, attribute, value) order.
    pub fn datoms(&self) -> Result<Vec<Value>, String> {
        let r = self.db.begin_read().map_err(fail)?;
        let eav = r.open_table(EAV).map_err(fail)?;
        Ok(datoms(&eav, i64::MIN, i64::MAX)?.into_iter().map(row).collect())
    }

    /// Whole entities from `lo` on, at most `n` datoms, and where the next page starts: `[[[e a v] …] next|nil]`.
    /// As khana-rkt: n + 1 datoms are read and the entity of the last goes to the next page; when that leaves
    /// nothing (one entity has more than n), n is doubled.
    pub fn page(&self, lo: Option<i64>, mut n: usize) -> Result<Value, String> {
        let r = self.db.begin_read().map_err(fail)?;
        let eav = r.open_table(EAV).map_err(fail)?;
        let from = eid(lo.unwrap_or(i64::MIN));
        loop {
            let mut got: Vec<Datom> = Vec::new();
            for entry in eav.range(from.as_slice()..).map_err(fail)?.take(n.saturating_add(1)) {
                let (k, v) = entry.map_err(fail)?;
                got.push(datom(k.value(), v.value())?);
            }
            let mut next = Value::Nil;
            if got.len() > n {
                let last = got[n].0;
                got.retain(|d| d.0 != last);
                if got.is_empty() {
                    n = n.saturating_mul(2);
                    continue;
                }
                next = Value::Int(last);
            }
            got.sort_by(by_datom);
            return Ok(Value::Vector(vec![Value::Vector(got.into_iter().map(row).collect()), next]));
        }
    }

    /// The datoms of `a` from the high end: the largest value first, then the largest entity; after `[v e]`.
    pub fn highest(&self, a: &str, cursor: Option<&Value>, n: usize) -> Result<Vec<Value>, String> {
        let r = self.db.begin_read().map_err(fail)?;
        let ave = r.open_table(AVE).map_err(fail)?;
        let mut from = a.as_bytes().to_vec();
        from.push(0);
        let cursor = match cursor {
            Some(c) => {
                let [v, e] = c.items()? else { return Err("a cursor is [value entity]".into()) };
                Some((v, e.int()?))
            }
            None => None,
        };
        let to = match cursor {
            Some((v, _)) => after(&bound_prefix(a, v)?),
            None => after(&from),
        };
        let mut out = Vec::new();
        for entry in ave.range(from.as_slice()..to.as_slice()).map_err(fail)?.rev() {
            if out.len() == n {
                break;
            }
            let (k, v) = entry.map_err(fail)?;
            let (e, v) = (trailing_eid(k.value()), edn::stored(v.value())?);
            if cursor.is_some_and(|(at, ce)| v == *at && e >= ce) {
                continue;
            }
            out.push(row((e, a.to_string(), v)));
        }
        Ok(out)
    }

    /// Every datom into a new file, in one durable commit.
    pub fn copy_to(&self, path: &str) -> Result<(), String> {
        let r = self.db.begin_read().map_err(fail)?;
        let copy = create(path)?;
        let w = copy.begin_write().map_err(fail)?;
        {
            let mut to = w.open_table(EAV).map_err(fail)?;
            for entry in r.open_table(EAV).map_err(fail)?.iter().map_err(fail)? {
                let (k, v) = entry.map_err(fail)?;
                to.insert(k.value(), v.value()).map_err(fail)?;
            }
            let mut to = w.open_table(AVE).map_err(fail)?;
            for entry in r.open_table(AVE).map_err(fail)?.iter().map_err(fail)? {
                let (k, v) = entry.map_err(fail)?;
                to.insert(k.value(), v.value()).map_err(fail)?;
            }
            let mut to = w.open_table(META).map_err(fail)?;
            for entry in r.open_table(META).map_err(fail)?.iter().map_err(fail)? {
                let (k, v) = entry.map_err(fail)?;
                to.insert(k.value(), v.value()).map_err(fail)?;
            }
        }
        w.commit().map_err(fail)
    }
}

fn row((e, a, v): Datom) -> Value {
    Value::Vector(vec![Value::Int(e), Value::Kw(a), v])
}

#[cfg(test)]
mod tests {
    use super::cache_bytes;

    #[test]
    fn cache_size_is_read_in_mib() {
        assert_eq!(cache_bytes(Some("64".into())), Some(64 << 20));
        assert_eq!(cache_bytes(Some(" 0 ".into())), Some(0));
        assert_eq!(cache_bytes(Some("lots".into())), None);
        assert_eq!(cache_bytes(Some(usize::MAX.to_string())), None);
        assert_eq!(cache_bytes(None), None);
    }
}
