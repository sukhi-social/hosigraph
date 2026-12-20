//! pull: an entity as a map, shaped by a pattern (khana-rkt's khana/pull.rkt).
//!
//! `[:a :ns/_ref :db/id *]`, `{:ref [...]}`, `{:ref 2}` or `{:ref ...}` to follow it again and again, and
//! `[:a :limit 5 :default 0 :as "x"]` (also `(limit :a 5)` and `(default :a 0)`).

use std::collections::{BTreeMap, BTreeSet};

use crate::edn::{kw, Value};
use crate::query::{Ave, Eav};
use crate::store::{holders, values_of, Attr, Schema};

const DEFAULT_LIMIT: usize = 1000;
const ID: &str = "db/id";

#[derive(Clone)]
pub enum Item {
    Star,
    Attr(Spec),
}

#[derive(Clone)]
pub struct Spec {
    /// the attribute read
    attr: String,
    /// the key in the answer
    key: Value,
    reverse: bool,
    limit: Option<usize>,
    default: Option<Value>,
    sub: Sub,
}

#[derive(Clone)]
enum Sub {
    None,
    /// a component met by `*`: all of it
    Component,
    Pattern(Vec<Item>),
    /// the level it is in, again; at most so many times
    Again(Option<usize>),
}

fn bad<T>(what: &str, x: &Value) -> Result<T, String> {
    Err(format!("Pull: {what} {}", crate::edn::write(x)))
}

/// `ns/_name` is the reverse of `ns/name`.
fn plain_spec(attr: &Value) -> Result<Spec, String> {
    let Value::Kw(a) = attr else { return bad("Bad attribute", attr) };
    let (ns, name) = match a.rsplit_once('/') {
        Some((ns, name)) => (Some(ns), name),
        None => (None, a.as_str()),
    };
    let (read, reverse) = match name.strip_prefix('_') {
        Some(n) => (ns.map_or_else(|| n.to_string(), |ns| format!("{ns}/{n}")), true),
        None => (a.clone(), false),
    };
    Ok(Spec { attr: read, key: attr.clone(), reverse, limit: Some(DEFAULT_LIMIT), default: None, sub: Sub::None })
}

fn spec(x: &Value) -> Result<Spec, String> {
    if let Value::Kw(_) = x {
        return plain_spec(x);
    }
    let parts = match x.items() {
        Ok(p) if !p.is_empty() => p,
        _ => return bad("Bad attribute spec", x),
    };
    let (mut s, options) = match parts {
        [Value::Sym(f), a, v] if f == "limit" || f == "default" => (plain_spec(a)?, vec![kw(f), v.clone()]),
        [a, rest @ ..] => (plain_spec(a)?, rest.to_vec()),
        [] => unreachable!(),
    };
    for pair in options.chunks(2) {
        let [option, v] = pair else { return bad("Odd options in", x) };
        match option {
            Value::Kw(o) | Value::Sym(o) if o == "limit" => {
                s.limit = match v {
                    Value::Nil => None,
                    v => Some(usize::try_from(v.int()?).map_err(|_| "Pull: a limit is not negative")?),
                }
            }
            Value::Kw(o) | Value::Sym(o) if o == "default" => s.default = Some(v.clone()),
            Value::Kw(o) | Value::Sym(o) if o == "as" => s.key = v.clone(),
            other => return bad("Unknown option", other),
        }
    }
    Ok(s)
}

pub fn parse(pattern: &Value) -> Result<Vec<Item>, String> {
    let Ok(items) = pattern.items() else { return bad("Pattern should be a vector, got", pattern) };
    let mut out = Vec::new();
    for x in items {
        match x {
            Value::Sym(s) | Value::Str(s) if s == "*" => out.push(Item::Star),
            Value::Map(m) => {
                for (k, v) in m {
                    let mut s = spec(k)?;
                    s.sub = match v {
                        Value::Sym(dots) if dots == "..." => Sub::Again(None),
                        Value::Int(n) if *n >= 0 => Sub::Again(Some(*n as usize)),
                        sub => Sub::Pattern(parse(sub)?),
                    };
                    out.push(Item::Attr(s));
                }
            }
            other => out.push(Item::Attr(spec(other)?)),
        }
    }
    Ok(out)
}

pub struct Puller<'a> {
    pub schema: &'a Schema,
    pub eav: &'a Eav,
    pub ave: &'a Ave,
}

/// How an entity was reached: the entities on the way, and how often each recursive key was followed.
#[derive(Clone, Default)]
struct Path {
    seen: BTreeSet<i64>,
    depths: BTreeMap<Value, usize>,
}

impl Puller<'_> {
    /// The map, or nil for an entity with nothing the pattern asks.
    pub fn pull(&self, pattern: &[Item], e: &Value) -> Result<Value, String> {
        let Value::Int(e) = e else { return Ok(Value::Nil) };
        let path = Path { seen: BTreeSet::from([*e]), ..Path::default() };
        Ok(self.entity(pattern, *e, &path)?.unwrap_or(Value::Nil))
    }

    fn attr(&self, a: &str) -> Attr {
        self.schema.get(a).cloned().unwrap_or_default()
    }

    fn entity(&self, items: &[Item], e: i64, path: &Path) -> Result<Option<Value>, String> {
        let attrs = crate::store::attributes_of(self.eav, e)?;
        if attrs.is_empty() {
            return Ok(None);
        }
        let mut out = BTreeMap::new();
        let mut named = BTreeSet::new();
        let mut star = false;
        for item in items {
            match item {
                Item::Star => star = true,
                Item::Attr(s) => {
                    if !s.reverse {
                        named.insert(s.attr.as_str());
                    }
                    self.spec(s, items, e, path, &mut out)?;
                }
            }
        }
        if star {
            for a in attrs.iter().filter(|a| !named.contains(a.as_str())) {
                let mut s = plain_spec(&Value::Kw(a.clone()))?;
                // the attribute as it is, even one named like a reverse
                (s.attr, s.reverse) = (a.clone(), false);
                if self.attr(a).component() {
                    s.sub = Sub::Component;
                }
                self.spec(&s, items, e, path, &mut out)?;
            }
        }
        if star || named.contains(ID) {
            out.insert(kw(ID), Value::Int(e));
        } else if out.is_empty() {
            return Ok(None);
        }
        Ok(Some(Value::Map(out.into_iter().collect())))
    }

    fn spec(
        &self,
        s: &Spec,
        level: &[Item],
        e: i64,
        path: &Path,
        out: &mut BTreeMap<Value, Value>,
    ) -> Result<(), String> {
        if s.attr == ID {
            out.insert(s.key.clone(), Value::Int(e));
            return Ok(());
        }
        let attr = self.attr(&s.attr);
        let (mut values, many, is_ref) = if s.reverse {
            let who = holders(self.ave, &s.attr, &Value::Int(e))?;
            (who.into_iter().map(Value::Int).collect::<Vec<_>>(), !attr.component(), true)
        } else {
            (values_of(self.eav, e, &s.attr)?, attr.many(), attr.is_ref())
        };
        if values.is_empty() {
            if let Some(d) = &s.default {
                out.insert(s.key.clone(), d.clone());
            }
            return Ok(());
        }
        values.sort_by(|a, b| a.compare(b).then_with(|| a.cmp(b)));
        values.truncate(if many { s.limit.unwrap_or(usize::MAX) } else { 1 });
        let mut pulled = Vec::new();
        for v in values {
            let id = match v {
                Value::Int(id) if is_ref => id,
                v => {
                    pulled.push(v);
                    continue;
                }
            };
            let stub = || Value::Map(vec![(kw(ID), Value::Int(id))]);
            let mut next = path.clone();
            next.seen.insert(id);
            match &s.sub {
                Sub::None => pulled.push(stub()),
                Sub::Pattern(sub) => pulled.push(self.entity(sub, id, &next)?.unwrap_or_else(stub)),
                // a component pulled by * is opened whole, unless that goes round: itself, or one above it
                Sub::Component if path.seen.contains(&id) => pulled.push(stub()),
                Sub::Component => pulled.push(self.entity(&[Item::Star], id, &next)?.unwrap_or_else(stub)),
                Sub::Again(most) => {
                    let done = path.depths.get(&s.key).copied().unwrap_or(0);
                    if path.seen.contains(&id) {
                        pulled.push(stub());
                    } else if most.is_none_or(|m| done < m) {
                        next.depths.insert(s.key.clone(), done + 1);
                        pulled.push(self.entity(level, id, &next)?.unwrap_or_else(stub));
                    }
                }
            }
        }
        if !pulled.is_empty() {
            let answer = if many { Value::Vector(pulled) } else { pulled.remove(0) };
            out.insert(s.key.clone(), answer);
        }
        Ok(())
    }
}
