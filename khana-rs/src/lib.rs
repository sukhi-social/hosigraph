//! khana: hosigraph's "now", on redb.  `op` is its door (the operations of khana-rkt's khana/hosi.rkt).

pub mod edn;
mod ffi;
mod pull;
mod query;
#[cfg(feature = "sara-plan")]
mod learn;
mod stats;
#[cfg(feature = "sara-plan")]
mod sara_plan;
pub use query::visited;
pub mod store;

use edn::{kw, Value};
use store::Store;

/// `[:ok value]` or `[:error "message"]`, as EDN text.
pub fn answer(result: Result<Value, String>) -> String {
    let v = match result {
        Ok(v) => vec![kw("ok"), v],
        Err(e) => vec![kw("error"), Value::Str(e)],
    };
    edn::write(&Value::Vector(v))
}

/// One request: an EDN map with `:op`.
pub fn op(store: &Store, m: &Value) -> Result<Value, String> {
    let arg = |k: &str| m.get(k).ok_or_else(|| format!("the request has no {k}"));
    match arg("op")?.keyword()? {
        "transact" => {
            store.transact(arg("ops")?.items()?)?;
            Ok(Value::Nil)
        }
        "retract-ranges" => {
            let extra = m.get("extra").filter(|v| **v != Value::Nil);
            Ok(Value::Int(store.retract_ranges(arg("ranges")?.items()?, extra)? as i64))
        }
        "backfill-tuples" => {
            let lo = m.get("lo").filter(|v| **v != Value::Nil).map(Value::int).transpose()?.unwrap_or(0);
            let next = store.backfill_tuples(lo, arg("n")?.int()?.max(1) as usize)?;
            Ok(next.map_or(Value::Nil, Value::Int))
        }
        "entity" => Ok(store.entities(std::slice::from_ref(arg("e")?))?.remove(0)),
        "entities" => Ok(Value::Vector(store.entities(arg("es")?.items()?)?)),
        "entity-and-count" => store.entity_and_count(arg("e")?),
        "count" => Ok(Value::Int(store.count()? as i64)),
        "schema-attrs" => Ok(Value::Vector(store.attrs())),
        "sync" => {
            store.sync()?;
            Ok(Value::Nil)
        }
        "datoms" => Ok(Value::Vector(store.datoms()?)),
        "page" => {
            let lo = m.get("lo").filter(|v| **v != Value::Nil).map(Value::int).transpose()?;
            store.page(lo, arg("n")?.int()?.max(1) as usize)
        }
        "highest" => {
            let cursor = m.get("cur").filter(|v| **v != Value::Nil);
            Ok(Value::Vector(store.highest(arg("a")?.keyword()?, cursor, arg("n")?.int()?.max(1) as usize)?))
        }
        "query" => {
            let q = Value::Vector(vec![arg("q")?.clone(), arg("in")?.clone()]);
            Ok(store.query_many(&[q])?.remove(0))
        }
        "copy-to" => {
            let Value::Str(path) = arg("path")? else { return Err("a path is a string".into()) };
            store.copy_to(path)?;
            Ok(Value::Nil)
        }
        "lookup" => Ok(Value::Vector(store.lookup(arg("a")?.keyword()?, arg("vs")?.items()?)?)),
        "query-many" => Ok(Value::Vector(store.query_many(arg("qs")?.items()?)?)),
        "highest-in" => {
            let cursor = m.get("cur").filter(|v| **v != Value::Nil);
            let n = arg("n")?.int()?.max(1) as usize;
            Ok(Value::Vector(store.highest_in(arg("a")?.keyword()?, arg("keys")?.items()?, cursor, n)?))
        }
        other => Err(format!("not implemented: {}", edn::write(&kw(other)))),
    }
}

