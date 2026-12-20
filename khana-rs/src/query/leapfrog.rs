//! Leapfrog Triejoin (Veldhuizen 2014): the variables are bound one at a time, in an order picked once, and the
//! values of a variable are those that every pattern naming it has.  Each pattern gives them sorted, and they are
//! intersected by seeking past one another, so no pairs are built that a third pattern then throws away (a
//! triangle of patterns, say).
//!
//! Only a query of patterns with a written attribute, comparisons and collection inputs; for any other this
//! answers None and the ordinary way runs.

use std::collections::BTreeSet;
use std::sync::atomic::Ordering;

use redb::ReadableTable;

use super::{row_of, Aev, Clause, Db, Env, Rows, Span, Term, VISITED};
use crate::edn::{Float, Value};
use crate::store::{after, av_prefix, eid, trailing_eid, value_key};

/// Where a seek starts: at `bytes`, or past them when `past`.  Empty bytes: the beginning.
struct Target {
    bytes: Vec<u8>,
    value: Value,
    past: bool,
}

type Found = Option<(Vec<u8>, Value)>;

/// What the other side of a pattern is: the slot of an earlier variable, or a value.
#[derive(Clone)]
enum Of {
    Bound(usize),
    Is(Value),
}

enum Column<'q> {
    /// entities that have the value for `a`
    Entities(&'q str, Of),
    /// values the entity has for `a`
    Values(Of, &'q str),
    /// entities that have `a` at all
    AllEntities(&'q str),
    /// values any entity has for `a`, within the keys its comparisons leave
    AllValues(&'q str, Option<&'q Span>),
    /// a collection input, in the order of the index
    List(Vec<(Vec<u8>, Value)>),
}

/// The least entity id at or past the target.
fn least_id(t: &Target) -> Result<Option<i64>, String> {
    let near = match t.value {
        _ if t.bytes.is_empty() => Some(i64::MIN),
        Value::Int(n) => Some(n),
        Value::Float(Float(d)) if !d.is_nan() => Some(d.ceil() as i64),
        // nil and booleans come before every number, the rest after
        Value::Nil | Value::Bool(_) => Some(i64::MIN),
        _ => None,
    };
    let Some(mut id) = near else { return Ok(None) };
    if !t.bytes.is_empty() {
        loop {
            let at = value_key(&Value::Int(id))?;
            if at > t.bytes || (!t.past && at == t.bytes) {
                break;
            }
            let Some(next) = id.checked_add(1) else { return Ok(None) };
            id = next;
        }
    }
    Ok(Some(id))
}

fn entity(id: i64) -> Result<Found, String> {
    let v = Value::Int(id);
    Ok(Some((value_key(&v)?, v)))
}

/// The first key at or after `from` that starts with `prefix`, with what it holds.
fn first(
    table: &impl ReadableTable<&'static [u8], &'static str>,
    prefix: &[u8],
    from: &[u8],
) -> Result<Option<(Vec<u8>, String)>, String> {
    let to = after(prefix);
    if from >= to.as_slice() {
        return Ok(None);
    }
    let mut range = table.range(from..to.as_slice()).map_err(|e| e.to_string())?;
    let Some(row) = range.next() else { return Ok(None) };
    let (k, v) = row.map_err(|e| e.to_string())?;
    Ok(Some((k.value().to_vec(), v.value().to_string())))
}

fn from_value(prefix: &[u8], t: &Target) -> Vec<u8> {
    let mut from = prefix.to_vec();
    from.extend(&t.bytes);
    // no value's bytes start another's, so past these bytes is past exactly this value
    if t.past && !t.bytes.is_empty() {
        after(&from)
    } else {
        from
    }
}

impl Column<'_> {
    fn seek(&self, db: &Db, aev: &Aev, env: &Env, t: &Target) -> Result<Found, String> {
        VISITED.fetch_add(1, Ordering::Relaxed);
        #[cfg(feature = "sara-plan")]
        db.pay(crate::learn::SEEK)?;
        let held = |of: &Of| match of {
            Of::Is(v) => v.clone(),
            Of::Bound(s) => env[*s].clone().expect("an earlier variable"),
        };
        match self {
            Column::Entities(a, v) => {
                let Some(id) = least_id(t)? else { return Ok(None) };
                let prefix = av_prefix(a, &held(v))?;
                let mut from = prefix.clone();
                from.extend(eid(id));
                match first(db.ave, &prefix, &from)? {
                    Some((k, _)) => entity(trailing_eid(&k)),
                    None => Ok(None),
                }
            }
            Column::AllEntities(a) => {
                let Some(id) = least_id(t)? else { return Ok(None) };
                let mut prefix = a.as_bytes().to_vec();
                prefix.push(0);
                let mut from = prefix.clone();
                from.extend(eid(id));
                match first(aev, &prefix, &from)? {
                    Some((k, _)) => entity(crate::store::un_eid(&k[prefix.len()..prefix.len() + 8])),
                    None => Ok(None),
                }
            }
            Column::Values(e, a) => {
                // a value that is no entity id has no datoms
                let Value::Int(id) = held(e) else { return Ok(None) };
                let mut prefix = eid(id).to_vec();
                prefix.extend(a.as_bytes());
                prefix.push(0);
                match first(db.eav, &prefix, &from_value(&prefix, t))? {
                    Some((k, v)) => Ok(Some((k[prefix.len()..].to_vec(), crate::edn::stored(&v)?))),
                    None => Ok(None),
                }
            }
            Column::AllValues(a, span) => {
                let mut prefix = a.as_bytes().to_vec();
                prefix.push(0);
                let mut from = from_value(&prefix, t);
                if let Some((low, _)) = span {
                    if *low > from {
                        from = low.clone();
                    }
                }
                let found = first(db.ave, &prefix, &from)?.filter(|(k, _)| span.is_none_or(|(_, high)| k < high));
                match found {
                    Some((k, v)) => Ok(Some((k[prefix.len()..k.len() - 8].to_vec(), crate::edn::stored(&v)?))),
                    None => Ok(None),
                }
            }
            Column::List(items) => {
                let at = items.partition_point(|(b, _)| *b < t.bytes || (t.past && *b == t.bytes));
                Ok(items.get(at).cloned())
            }
        }
    }
}

struct Level<'q> {
    slot: usize,
    columns: Vec<Column<'q>>,
    /// comparisons whose last variable is this one
    checks: Vec<&'q Clause>,
}

struct Pattern<'q> {
    e: Option<Of>,
    a: &'q str,
    v: Option<Of>,
    span: Option<&'q Span>,
}

impl Db<'_> {
    pub(super) fn leapfrog(&self, aev: &Aev, clauses: &[Clause], env: &mut Env, find: &[usize]) -> Result<Option<Rows>, String> {
        // a scalar input is a constant here
        let of = |t: &Term, env: &Env| match t {
            Term::Var(s) => Some(match &env[*s] {
                Some(v) => Of::Is(v.clone()),
                None => Of::Bound(*s),
            }),
            Term::Const(v) => Some(Of::Is(v.clone())),
            Term::Blank => None,
        };
        let mut patterns = Vec::new();
        let mut lists: Vec<(usize, &[Value])> = Vec::new();
        let mut compares = Vec::new();
        for c in clauses {
            match c {
                Clause::Pattern(e, a, v, span) => {
                    let p = Pattern { e: of(e, env), a, v: of(v, env), span: span.as_ref() };
                    // the nested loops refuse a lookup ref and give nothing for another non-id: leave both to them
                    if matches!(&p.e, Some(Of::Is(x)) if !matches!(x, Value::Int(_))) {
                        return Ok(None);
                    }
                    if matches!((&p.e, &p.v), (Some(Of::Bound(x)), Some(Of::Bound(y))) if x == y) {
                        return Ok(None);
                    }
                    patterns.push(p);
                }
                Clause::Among(s, values) if env[*s].is_none() => {
                    if values.iter().any(|v| matches!(v, Value::Vector(_) | Value::Map(_) | Value::Set(_) | Value::List(_))) {
                        return Ok(None);
                    }
                    lists.push((*s, values));
                }
                Clause::Compare(..) => compares.push(c),
                _ => return Ok(None),
            }
        }

        // the variables, and for each a guess at how many values it has: the fewest first, then those a pattern
        // ties to one already picked
        let mut vars = BTreeSet::new();
        for p in &patterns {
            for side in [&p.e, &p.v] {
                if let Some(Of::Bound(s)) = side {
                    vars.insert(*s);
                }
            }
        }
        vars.extend(lists.iter().map(|l| l.0));
        let mut order: Vec<usize> = Vec::new();
        while order.len() < vars.len() {
            let mut best: Option<(bool, usize, usize)> = None;
            for &s in vars.iter().filter(|s| !order.contains(s)) {
                let mut tied = order.is_empty();
                let mut size = usize::MAX;
                for (l, values) in &lists {
                    if *l == s {
                        size = size.min(values.len());
                    }
                }
                for p in &patterns {
                    let unique = self.schema.get(p.a).is_some_and(|x| x.unique());
                    let many = self.schema.get(p.a).is_some_and(|x| x.many());
                    let (is_e, is_v) = (matches!(p.e, Some(Of::Bound(x)) if x == s), matches!(p.v, Some(Of::Bound(x)) if x == s));
                    if !is_e && !is_v {
                        continue;
                    }
                    let n = match (if is_e { &p.v } else { &p.e }, is_e) {
                        (Some(Of::Is(v)), true) => self.holding(p.a, std::slice::from_ref(v), Self::CAP)?,
                        (Some(Of::Is(_)), false) => if many { 3 } else { 1 },
                        (Some(Of::Bound(x)), _) if order.contains(x) => {
                            tied = true;
                            match (is_e, unique, many) {
                                (true, true, _) => 1,
                                (true, false, _) => 50,
                                (false, _, true) => 3,
                                (false, _, false) => 1,
                            }
                        }
                        _ => match p.span.filter(|_| is_v) {
                            // a narrow range is as good a start as a value
                            Some((from, to)) => super::count(self.ave, from, to, Self::CAP)?,
                            None => Self::CAP + self.size_of(p.a)?,
                        },
                    };
                    size = size.min(n);
                }
                let key = (!tied, size, s);
                if best.is_none_or(|b| key < b) {
                    best = Some(key);
                }
            }
            order.push(best.expect("a variable left").2);
        }

        let at = |s: usize| order.iter().position(|&x| x == s);
        let mut levels: Vec<Level> = order.iter().map(|&slot| Level { slot, columns: Vec::new(), checks: Vec::new() }).collect();
        for (s, values) in lists {
            let mut items = values.iter().map(|v| Ok((value_key(v)?, v.clone()))).collect::<Result<Vec<_>, String>>()?;
            items.sort_by(|x, y| x.0.cmp(&y.0));
            levels[at(s).expect("a variable")].columns.push(Column::List(items));
        }
        // patterns with nothing to bind: they hold or the answer is empty
        let mut fixed = Vec::new();
        for p in patterns {
            match (p.e, p.v) {
                (Some(Of::Bound(e)), Some(Of::Bound(v))) => {
                    let (i, j) = (at(e).expect("a variable"), at(v).expect("a variable"));
                    if i < j {
                        levels[i].columns.push(Column::AllEntities(p.a));
                        levels[j].columns.push(Column::Values(Of::Bound(e), p.a));
                    } else {
                        levels[j].columns.push(Column::AllValues(p.a, p.span));
                        levels[i].columns.push(Column::Entities(p.a, Of::Bound(v)));
                    }
                }
                (Some(Of::Bound(e)), v) => {
                    let column = v.map_or(Column::AllEntities(p.a), |v| Column::Entities(p.a, v));
                    levels[at(e).expect("a variable")].columns.push(column);
                }
                (e, Some(Of::Bound(v))) => {
                    let column = e.map_or(Column::AllValues(p.a, p.span), |e| Column::Values(e, p.a));
                    levels[at(v).expect("a variable")].columns.push(column);
                }
                (Some(Of::Is(e)), v) => fixed.push((Column::Values(Of::Is(e), p.a), v)),
                (None, v) => fixed.push((Column::AllValues(p.a, None), v)),
            }
        }
        for c in compares {
            let Clause::Compare(_, a, b) = c else { unreachable!() };
            let mut last = None;
            for t in [a, b] {
                match t {
                    Term::Var(s) if env[*s].is_none() => match at(*s) {
                        Some(i) => last = last.max(Some(i)),
                        None => return Ok(None),
                    },
                    Term::Blank => return Ok(None),
                    _ => {}
                }
            }
            match last {
                Some(i) => levels[i].checks.push(c),
                // known before anything is read
                None => {
                    if !self.holds(c, env)? {
                        return Ok(Some(Rows::new()));
                    }
                }
            }
        }
        if find.iter().any(|&s| env[s].is_none() && at(s).is_none()) {
            return Ok(None);
        }

        for (column, v) in fixed {
            let target = match &v {
                Some(Of::Is(v)) => Target { bytes: value_key(v)?, value: v.clone(), past: false },
                _ => Target { bytes: Vec::new(), value: Value::Nil, past: false },
            };
            let found = column.seek(self, aev, env, &target)?;
            if !found.is_some_and(|f| target.bytes.is_empty() || f.0 == target.bytes) {
                return Ok(Some(Rows::new()));
            }
        }
        let mut rows = Rows::new();
        self.level(aev, &levels, env, find, &mut rows)?;
        Ok(Some(rows))
    }

    /// The datoms of the attribute, up to `CAP`: kept counts when the planner's statistics are built, as counting
    /// them for every run takes longer than a small join.
    fn size_of(&self, a: &str) -> Result<usize, String> {
        #[cfg(feature = "sara-plan")]
        return Ok((self.stats.of(self.ave, a)? as usize).min(Self::CAP));
        #[cfg(not(feature = "sara-plan"))]
        {
            let (from, to) = super::whole(a);
            super::count(self.ave, &from, &to, Self::CAP)
        }
    }

    fn holds(&self, c: &Clause, env: &mut Env) -> Result<bool, String> {
        self.run(std::slice::from_ref(c), env, &mut |_| Ok(true))
    }

    /// Each value of this level's variable that all its columns have, and under it the levels after.
    fn level(&self, aev: &Aev, levels: &[Level], env: &mut Env, find: &[usize], rows: &mut Rows) -> Result<(), String> {
        let Some((level, rest)) = levels.split_first() else {
            rows.insert(row_of(env, find)?);
            return Ok(());
        };
        let n = level.columns.len();
        let mut target = Target { bytes: Vec::new(), value: Value::Nil, past: false };
        let (mut turn, mut agreed) = (0, 0);
        loop {
            let Some((bytes, value)) = level.columns[turn % n].seek(self, aev, env, &target)? else { break };
            if !target.past && !target.bytes.is_empty() && bytes == target.bytes {
                agreed += 1;
            } else {
                agreed = 1;
                target = Target { bytes, value, past: false };
            }
            turn += 1;
            if agreed == n {
                env[level.slot] = Some(target.value.clone());
                let mut ok = true;
                for c in &level.checks {
                    ok = ok && self.holds(c, env)?;
                }
                if ok {
                    self.level(aev, rest, env, find, rows)?;
                }
                env[level.slot] = None;
                target.past = true;
                agreed = 0;
            }
        }
        Ok(())
    }
}
