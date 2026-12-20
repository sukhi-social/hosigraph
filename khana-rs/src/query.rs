//! The Datalog hosigraph's callers ask: patterns, not, not-join, or-join with and, comparisons, scalar and
//! collection inputs, order-by, limit and offset.  Anything else is refused.
//!
//! A query is compiled to clauses over numbered slots, put in an order once, and run one row at a time.

use std::collections::{BTreeMap, BTreeSet};

use redb::{ReadOnlyTable, ReadableTable};
#[cfg(feature = "sara-plan")]
use redb::ReadableTableMetadata;

use crate::edn::{self, Float, Value};
use crate::pull::{self, Puller};
#[cfg(feature = "sara-plan")]
use crate::sara_plan::How;
use crate::store::{av_prefix, bound_prefix, has, holders, values_in, values_of, Schema};

pub type Eav = ReadOnlyTable<&'static [u8], &'static str>;
pub type Ave = ReadOnlyTable<&'static [u8], &'static str>;
#[cfg(feature = "leapfrog")]
pub type Aev = ReadOnlyTable<&'static [u8], &'static str>;

#[cfg(feature = "leapfrog")]
mod leapfrog;
#[cfg(feature = "sara-plan")]
mod uct;

#[derive(Clone)]
enum Term {
    Var(usize),
    Const(Value),
    Blank,
}

#[derive(Clone)]
enum Clause {
    /// entity, attribute, value, and the part of the index the value can be in when a comparison narrows it
    Pattern(Term, String, Term, Option<Span>),
    /// a pattern whose attribute is a variable (its slot)
    Every(Term, usize, Term),
    /// a collection input: each of the values in turn
    Among(usize, Vec<Value>),
    Compare(String, Term, Term),
    Not(Vec<usize>, Vec<Clause>),
    Or(Vec<usize>, Vec<Vec<Clause>>),
}

/// Keys `from..to` of the `ave` table.
type Span = (Vec<u8>, Vec<u8>);

/// How much the clauses alone narrow the rows.
#[derive(PartialEq)]
enum Narrowed {
    No,
    /// a value or an input picks few rows
    ByValue,
    /// only a range does: the rows may still be found sooner in order, if the range lies where the read starts
    ByRange,
}

type Scope = BTreeMap<String, usize>;
type Env = Vec<Option<Value>>;

fn refuse<T>(what: &Value) -> Result<T, String> {
    Err(format!("not implemented: {}", edn::write(what)))
}

fn is_var(v: &Value) -> Option<&str> {
    matches!(v, Value::Sym(s) if s.starts_with('?')).then(|| match v {
        Value::Sym(s) => s.as_str(),
        _ => unreachable!(),
    })
}

struct Compiler {
    slots: usize,
}

impl Compiler {
    fn slot(&mut self, scope: &mut Scope, name: &str) -> usize {
        *scope.entry(name.to_string()).or_insert_with(|| {
            self.slots += 1;
            self.slots - 1
        })
    }

    fn term(&mut self, scope: &mut Scope, v: &Value) -> Result<Term, String> {
        Ok(match v {
            Value::Sym(s) if s == "_" => Term::Blank,
            Value::Sym(_) => match is_var(v) {
                Some(name) => Term::Var(self.slot(scope, name)),
                None => return refuse(v),
            },
            Value::Vector(_) | Value::List(_) | Value::Map(_) | Value::Set(_) => return refuse(v),
            other => Term::Const(other.clone()),
        })
    }

    /// The clauses of one level.  The variables its patterns and or-joins name are declared first, so that a
    /// `not` written before them shares them.
    fn level(&mut self, scope: &mut Scope, clauses: &[Value]) -> Result<Vec<Clause>, String> {
        for c in clauses {
            match c {
                Value::Vector(p) if !matches!(p.first(), Some(Value::List(_))) => {
                    for name in p.iter().filter_map(is_var) {
                        self.slot(scope, name);
                    }
                }
                Value::List(l) if l.first() == Some(&edn::sym("or-join")) => {
                    for v in l.get(1).map(Value::items).transpose()?.unwrap_or_default() {
                        if let Some(name) = is_var(v) {
                            self.slot(scope, name);
                        }
                    }
                }
                _ => {}
            }
        }
        clauses.iter().map(|c| self.clause(scope, c)).collect()
    }

    fn clause(&mut self, scope: &mut Scope, c: &Value) -> Result<Clause, String> {
        match c {
            Value::Vector(p) => match p.as_slice() {
                [Value::List(call)] => match call.as_slice() {
                    [Value::Sym(op), a, b] if ["=", "not=", "<", ">", "<=", ">="].contains(&op.as_str()) => {
                        Ok(Clause::Compare(op.clone(), self.term(scope, a)?, self.term(scope, b)?))
                    }
                    _ => refuse(c),
                },
                [e, Value::Kw(a), rest @ ..] if rest.len() <= 1 => {
                    crate::store::attribute_name(a)?;
                    let v = match rest.first() {
                        Some(v) => self.term(scope, v)?,
                        None => Term::Blank,
                    };
                    Ok(Clause::Pattern(self.term(scope, e)?, a.clone(), v, None))
                }
                [e, a, rest @ ..] if rest.len() <= 1 && is_var(a).is_some() => {
                    let v = match rest.first() {
                        Some(v) => self.term(scope, v)?,
                        None => Term::Blank,
                    };
                    let a = self.slot(scope, is_var(a).expect("a variable"));
                    Ok(Clause::Every(self.term(scope, e)?, a, v))
                }
                _ => refuse(c),
            },
            Value::List(l) => match l.as_slice() {
                [Value::Sym(s), body @ ..] if s == "not" => {
                    let mut inner = scope.clone();
                    let body = self.level(&mut inner, body)?;
                    let mut used = BTreeSet::new();
                    uses(&body, &mut used);
                    let shared = scope.values().copied().filter(|s| used.contains(s)).collect();
                    Ok(Clause::Not(shared, body))
                }
                [Value::Sym(s), vars, body @ ..] if s == "not-join" => {
                    let (join, mut inner) = self.join(scope, vars)?;
                    Ok(Clause::Not(join, self.level(&mut inner, body)?))
                }
                [Value::Sym(s), vars, branches @ ..] if s == "or-join" => {
                    let (join, seed) = self.join(scope, vars)?;
                    let branches = branches
                        .iter()
                        .map(|b| {
                            let parts = match b {
                                Value::List(l) if l.first() == Some(&edn::sym("and")) => &l[1..],
                                one => std::slice::from_ref(one),
                            };
                            self.level(&mut seed.clone(), parts)
                        })
                        .collect::<Result<_, _>>()?;
                    Ok(Clause::Or(join, branches))
                }
                _ => refuse(c),
            },
            _ => refuse(c),
        }
    }

    /// The listed variables, and a scope that holds them and nothing else.
    fn join(&mut self, scope: &mut Scope, vars: &Value) -> Result<(Vec<usize>, Scope), String> {
        let mut join = Vec::new();
        let mut inner = Scope::new();
        for v in vars.items()? {
            let Some(name) = is_var(v) else { return refuse(vars) };
            let s = self.slot(scope, name);
            inner.insert(name.to_string(), s);
            join.push(s);
        }
        Ok((join, inner))
    }
}

fn uses(clauses: &[Clause], out: &mut BTreeSet<usize>) {
    let term = |t: &Term, out: &mut BTreeSet<usize>| {
        if let Term::Var(s) = t {
            out.insert(*s);
        }
    };
    for c in clauses {
        match c {
            Clause::Pattern(e, _, v, _) => {
                term(e, out);
                term(v, out);
            }
            Clause::Every(e, a, v) => {
                term(e, out);
                out.insert(*a);
                term(v, out);
            }
            Clause::Among(s, _) => {
                out.insert(*s);
            }
            Clause::Compare(_, a, b) => {
                term(a, out);
                term(b, out);
            }
            Clause::Not(join, _) | Clause::Or(join, _) => out.extend(join),
        }
    }
}

/// Every key of the attribute.
fn whole(a: &str) -> Span {
    let mut from = a.as_bytes().to_vec();
    from.push(0);
    let to = crate::store::after(&from);
    (from, to)
}

/// Gives each pattern of this level the range its comparisons with a known value leave.  The bytes of the index
/// sort as the values do, kinds included, so the range holds exactly what the comparison lets through.  The
/// comparisons stay and are checked as before.
fn narrow(clauses: &mut [Clause], known: &BTreeMap<usize, Vec<Value>>, scalars: &BTreeSet<usize>) {
    let value = |t: &Term| match t {
        Term::Const(v) => Some(v.clone()),
        Term::Var(s) if scalars.contains(s) => known.get(s).and_then(|v| v.first()).cloned(),
        _ => None,
    };
    // (the variable, `op`, the value): `?v op c`
    let bounds: Vec<(usize, String, Value)> = clauses
        .iter()
        .filter_map(|c| {
            let Clause::Compare(op, a, b) = c else { return None };
            match (a, b) {
                (Term::Var(s), b) if !scalars.contains(s) => Some((*s, op.clone(), value(b)?)),
                (a, Term::Var(s)) if !scalars.contains(s) => {
                    let flipped = match op.as_str() {
                        "<" => ">",
                        ">" => "<",
                        "<=" => ">=",
                        ">=" => "<=",
                        same => same,
                    };
                    Some((*s, flipped.to_string(), value(a)?))
                }
                _ => None,
            }
        })
        .collect();
    for c in clauses {
        let Clause::Pattern(_, a, Term::Var(v), span) = c else { continue };
        for (_, op, limit) in bounds.iter().filter(|b| b.0 == *v) {
            // a value the index cannot hold narrows nothing
            let Ok(at) = bound_prefix(a, limit) else { continue };
            let past = crate::store::after(&at);
            let (mut from, mut to) = span.clone().unwrap_or_else(|| whole(a));
            match op.as_str() {
                "<" => to = to.min(at),
                "<=" => to = to.min(past),
                ">" => from = from.max(past),
                ">=" => from = from.max(at),
                "=" => (from, to) = (from.max(at), to.min(past)),
                _ => continue,
            }
            let to = to.max(from.clone());
            *span = Some((from, to));
        }
    }
}

/// Gives a variable the value, or says whether what the term already holds is that value.
fn unify(t: &Term, value: Value, env: &mut Env) -> bool {
    match t {
        Term::Var(s) => match &env[*s] {
            Some(held) => *held == value,
            None => {
                env[*s] = Some(value);
                true
            }
        },
        Term::Const(c) => *c == value,
        Term::Blank => true,
    }
}

static VISITED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// How many index entries the patterns of all queries have looked at (for comparing orders).
pub fn visited() -> u64 {
    VISITED.load(std::sync::atomic::Ordering::Relaxed)
}

/// What decides whether an order can run: each clause's kind and variables, and what is bound.  An order is
/// remembered under this, so one made for other clauses is never taken (a `not` run too early answers otherwise).
#[cfg(feature = "sara-plan")]
fn shape_of(clauses: &[Clause], bound: &BTreeSet<usize>) -> String {
    let term = |t: &Term| match t {
        Term::Var(s) => format!("?{s}"),
        Term::Const(_) => "c".into(),
        Term::Blank => "_".into(),
    };
    let clause = |c: &Clause| match c {
        Clause::Pattern(e, a, v, _) => format!("p {} {a:?} {}", term(e), term(v)),
        Clause::Every(e, a, v) => format!("e {} ?{a} {}", term(e), term(v)),
        Clause::Among(s, _) => format!("in ?{s}"),
        Clause::Compare(op, a, b) => format!("{op} {} {}", term(a), term(b)),
        Clause::Not(join, _) => format!("not {join:?}"),
        Clause::Or(join, _) => format!("or {join:?}"),
    };
    format!("{:?} {bound:?}", clauses.iter().map(clause).collect::<Vec<_>>())
}

struct Db<'a> {
    /// for the tree search: what one order's run has done, lookups that find nothing included, and where to stop
    #[cfg(feature = "sara-plan")]
    work: std::cell::Cell<u64>,
    /// how many times this query has been asked, when it is learning
    #[cfg(feature = "sara-plan")]
    asked: i64,
    /// while an order is profiled: where its clauses begin, and how often each place was entered
    #[cfg(feature = "sara-plan")]
    profile: std::cell::RefCell<Option<(usize, Vec<u64>)>>,
    /// what clauses have let through before, by (place in the query, ends known), for `estimate`
    #[cfg(feature = "sara-plan")]
    seen: std::cell::RefCell<crate::learn::Seen>,
    /// the ordered read gave up
    gave_up: std::cell::Cell<bool>,
    #[cfg(feature = "sara-plan")]
    limit: std::cell::Cell<u64>,
    stats: &'a crate::stats::Stats,
    /// what `estimate` has counted for this query: each clause is asked about four times
    #[cfg(feature = "sara-plan")]
    held: std::cell::RefCell<BTreeMap<(String, Vec<Value>), usize>>,
    schema: &'a Schema,
    /// what the inputs give a slot, known before the query runs
    known: BTreeMap<usize, Vec<Value>>,
    eav: &'a Eav,
    ave: &'a Ave,
}

/// How many keys are in `from..to`, counting no further than `cap`.
fn count(ave: &Ave, from: &[u8], to: &[u8], cap: usize) -> Result<usize, String> {
    let mut n = 0;
    for row in ave.range(from..to).map_err(|e| e.to_string())? {
        row.map_err(|e| e.to_string())?;
        n += 1;
        if n == cap {
            break;
        }
    }
    Ok(n)
}

type Rows = BTreeSet<Vec<Value>>;

/// A limit, or what the environment sets instead: the logs and edge cases are too small to reach the ordered
/// read otherwise.  RUST_KHANA_SELECTIVE=0 takes it whenever a query has the shape; RUST_KHANA_BUDGET=3 makes
/// it give up almost at once.
fn setting(name: &str, default: usize) -> usize {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

impl Db<'_> {
    /// Counting stops here; a clause with this many rows or more is not a selective one.
    const CAP: usize = 2_000;
    /// Entries an ordered read tries before turning to a narrow range.
    const TRY: usize = 200;
    /// Index entries an ordered read looks at before it gives up (khana/engine.rkt `DRIVE-BUDGET`).
    const BUDGET: usize = 20_000;

    /// How many datoms of `a` hold one of the values, counting no further than `CAP`.
    fn holding(&self, a: &str, values: &[Value], cap: usize) -> Result<usize, String> {
        let mut n = 0;
        for v in values {
            if n >= cap {
                break;
            }
            let from = av_prefix(a, v)?;
            n += count(self.ave, &from, &crate::store::after(&from), cap - n)?;
        }
        Ok(n)
    }

    /// A guess at the rows a clause makes from one row; None when it cannot run yet.
    fn cost(&self, c: &Clause, bound: &BTreeSet<usize>) -> Result<Option<usize>, String> {
        let known = |t: &Term| match t {
            Term::Var(s) => bound.contains(s),
            Term::Const(_) => true,
            Term::Blank => false,
        };
        Ok(match c {
            Clause::Compare(_, a, b) => (known(a) && known(b)).then_some(0),
            Clause::Not(join, _) => join.iter().all(|s| bound.contains(s)).then_some(0),
            Clause::Or(join, _) => join.iter().all(|s| bound.contains(s)).then_some(3),
            Clause::Among(_, values) => Some(values.len() * 2),
            // one entity's datoms are few; without the entity it reads everything, so it runs last
            Clause::Every(e, _, _) => Some(if known(e) { 40 } else { 16 * Self::CAP }),
            Clause::Pattern(e, a, v, span) => Some(match (known(e), v) {
                (true, v) if known(v) => 1,
                (true, _) => 2,
                (false, Term::Const(v)) => 2 + self.holding(a, std::slice::from_ref(v), Self::CAP)?,
                (false, Term::Var(s)) if bound.contains(s) && self.known.contains_key(s) => {
                    let values = &self.known[s];
                    2 + self.holding(a, values, Self::CAP)? / values.len().max(1)
                }
                (false, v) if known(v) => {
                    if self.schema.get(a).is_some_and(|p| p.unique()) {
                        3
                    } else {
                        50
                    }
                }
                (false, _) => {
                    // the whole attribute is not counted again for every query: that took longer than most queries
                    let n = match span {
                        Some((from, to)) => count(self.ave, from, to, Self::CAP)?,
                        None => (self.stats.of(self.ave, a)? as usize).min(Self::CAP),
                    };
                    // a narrow range is as good a start as a value
                    if span.is_some() && n < Self::CAP {
                        2 + n
                    } else {
                        4 * Self::CAP + n
                    }
                }
            }),
        })
    }

    /// The clauses in the order to run them.
    fn plan(&self, mut pending: Vec<Clause>, mut bound: BTreeSet<usize>) -> Result<Vec<Clause>, String> {
        #[cfg(feature = "sara-plan")]
        let order = match std::env::var("RUST_KHANA_PLAN").as_deref() {
            Ok("rust") => self.greedy(&pending, bound.clone())?,
            // every order is tried, so only a few clauses
            Ok("best") if pending.len() <= 8 => self.by_sara(&pending, &bound, How::Best)?,
            Ok("rank") => self.by_sara(&pending, &bound, How::Rank)?,
            _ => self.by_sara(&pending, &bound, How::Greedy)?,
        };
        #[cfg(not(feature = "sara-plan"))]
        let order = self.greedy(&pending, bound.clone())?;
        if order.len() < pending.len() {
            return Err("insufficient bindings".into());
        }
        let mut taken: Vec<Option<Clause>> = pending.drain(..).map(Some).collect();
        let mut out = Vec::new();
        for i in order {
            let next = match taken[i].take().ok_or("a clause planned twice")? {
                Clause::Not(join, body) => Clause::Not(join, self.plan(body, bound.clone())?),
                Clause::Or(join, branches) => {
                    let branches = branches.into_iter().map(|b| self.plan(b, bound.clone())).collect::<Result<_, _>>()?;
                    Clause::Or(join, branches)
                }
                c => c,
            };
            uses(std::slice::from_ref(&next), &mut bound);
            out.push(next);
        }
        Ok(out)
    }

    /// Starts counting how often each place of `plan` is entered.
    #[cfg(feature = "sara-plan")]
    fn profile(&self, plan: &[Clause]) {
        *self.profile.borrow_mut() = Some((plan.as_ptr() as usize, vec![0; plan.len() + 1]));
    }

    #[cfg(feature = "sara-plan")]
    fn profiled(&self) -> Vec<u64> {
        self.profile.borrow_mut().take().map(|p| p.1).unwrap_or_default()
    }

    /// What is left of the plan has been entered: the clauses of a `not` or a branch are elsewhere and not counted.
    #[cfg(feature = "sara-plan")]
    fn entered(&self, clauses: &[Clause]) {
        if let Some((base, counts)) = self.profile.borrow_mut().as_mut() {
            let from = (clauses.as_ptr() as usize).wrapping_sub(*base);
            let size = std::mem::size_of::<Clause>();
            if from % size == 0 && from / size < counts.len() {
                counts[from / size] += 1;
            }
        }
    }

    /// How heavy the scalar inputs are: a query whose input has thousands of datoms wants another order than the
    /// same text with an input that has a few.  By powers of four.
    #[cfg(feature = "sara-plan")]
    fn heaviness(&self, clauses: &[Clause], env: &Env) -> Result<Vec<u32>, String> {
        let mut out = Vec::new();
        for c in clauses {
            if let Clause::Pattern(_, a, Term::Var(s), _) = c {
                if let Some(value) = &env[*s] {
                    let n = self.holding(a, std::slice::from_ref(value), Self::CAP)?;
                    out.push((n + 1).ilog2() / 2);
                }
            }
        }
        Ok(out)
    }

    /// `learn` and `feedback`: the order of the top level by the planner of the arm, run and learned from.
    #[cfg(feature = "sara-plan")]
    fn learned_run(
        &self,
        learned: &crate::learn::Learned,
        key: &str,
        arm: usize,
        clauses: &[Clause],
        bound: &BTreeSet<usize>,
        env: &Env,
        find: &[usize],
    ) -> Result<Rows, String> {
        use crate::learn::{BEST, FEEDBACK, RANK};
        let shape = shape_of(clauses, bound);
        let order = match learned.order(key, arm, &shape) {
            Some(order) => order,
            None => {
                let how = match arm {
                    BEST | FEEDBACK if clauses.len() <= 8 => Some(How::Best),
                    RANK | FEEDBACK => Some(How::Rank),
                    // and leapfrog's arm, here only for a query it does not take
                    _ => None,
                };
                if arm == FEEDBACK {
                    *self.seen.borrow_mut() = learned.seen(key);
                }
                let order = match how {
                    Some(how) => self.by_sara(clauses, bound, how)?,
                    None => self.greedy(clauses, bound.clone())?,
                };
                self.seen.borrow_mut().clear();
                learned.keep(key, arm, shape, &order);
                order
            }
        };
        // Any but the cheapest so far, greedy too, is given up as the tree search gives up an order, and the
        // cheapest runs instead
        let other = learned.cheapest(key).filter(|c| c.0 != arm);
        let limit = other.map_or(u64::MAX, |c| c.1.saturating_mul(uct::PATIENCE).max(uct::FLOOR));
        match self.attempt(learned, key, clauses, &order, bound, env, find, limit) {
            Err(e) if e == uct::OVER => {
                let order = match other.and_then(|c| learned.order(key, c.0, &shape_of(clauses, bound))) {
                    Some(order) => order,
                    None => self.greedy(clauses, bound.clone())?,
                };
                let rows = self.attempt(learned, key, clauses, &order, bound, env, find, u64::MAX)?;
                // the arm is charged what it was allowed
                self.work.set(limit);
                Ok(rows)
            }
            ran => ran,
        }
    }

    /// The cheapest that can run, each time.
    fn greedy(&self, clauses: &[Clause], mut bound: BTreeSet<usize>) -> Result<Vec<usize>, String> {
        let mut left: Vec<usize> = (0..clauses.len()).collect();
        let mut out = Vec::new();
        while !left.is_empty() {
            let mut best: Option<(usize, usize)> = None;
            for (at, &i) in left.iter().enumerate() {
                if let Some(n) = self.cost(&clauses[i], &bound)? {
                    if best.is_none_or(|(m, _)| n < m) {
                        best = Some((n, at));
                    }
                }
            }
            // nothing else can run: an or-join binds its variables itself
            let at = match best {
                Some((_, at)) => at,
                None => match left.iter().position(|&i| matches!(clauses[i], Clause::Or(..))) {
                    Some(at) => at,
                    None => break,
                },
            };
            let i = left.remove(at);
            uses(std::slice::from_ref(&clauses[i]), &mut bound);
            out.push(i);
        }
        Ok(out)
    }

    #[cfg(feature = "sara-plan")]
    fn by_sara(&self, clauses: &[Clause], bound: &BTreeSet<usize>, how: How) -> Result<Vec<usize>, String> {
        let best = !matches!(how, How::Greedy);
        let mut nodes = clauses.iter().map(|c| self.node(c, best)).collect::<Result<Vec<_>, _>>()?;
        for (&(i, at), &(into, out)) in self.seen.borrow().iter() {
            if let Some(node) = nodes.get_mut(i) {
                // rows out for each in, in thousandths; reading them is at least the one step
                let fan = i64::try_from(out.saturating_mul(1_000) / into).unwrap_or(i64::MAX / 4).min(1_000_000_000_000);
                (node.table[at].1, node.table[at].2) = (fan.max(1_000), fan);
            }
        }
        let bound: Vec<i64> = bound.iter().map(|&s| s as i64).collect();
        crate::sara_plan::order(&nodes, &bound, how)
    }

    /// A clause as numbers: what it needs, and what it costs when its two gates are known or not.
    #[cfg(feature = "sara-plan")]
    fn node(&self, c: &Clause, best: bool) -> Result<crate::sara_plan::Node, String> {
        let gate = |t: &Term| match t {
            Term::Var(s) => *s as i64,
            Term::Const(_) => -1,
            Term::Blank => -2,
        };
        let (need, gates): (Vec<i64>, (i64, i64)) = match c {
            Clause::Compare(_, a, b) => (vec![gate(a), gate(b)].into_iter().filter(|&g| g != -1).collect(), (-1, -1)),
            Clause::Not(join, _) => (join.iter().map(|&s| s as i64).collect(), (-1, -1)),
            Clause::Or(join, _) => (join.iter().map(|&s| s as i64).collect(), (-1, -1)),
            Clause::Among(s, _) => (Vec::new(), (*s as i64, -1)),
            Clause::Every(e, _, v) => (Vec::new(), (gate(e), gate(v))),
            Clause::Pattern(e, _, v, _) => (Vec::new(), (gate(e), gate(v))),
        };
        let mut table = [(0, 0, 0); 4];
        for (at, row) in table.iter_mut().enumerate() {
            let known = [(gates.0, at & 2 != 0), (gates.1, at & 1 != 0)];
            // a gate that is -1 is known and one that is -2 is not, whatever the row says: those rows are not read
            let mut sim: BTreeSet<usize> = known.iter().filter(|g| g.0 >= 0 && g.1).map(|g| g.0 as usize).collect();
            sim.extend(need.iter().filter(|&&s| s >= 0).map(|&s| s as usize));
            let greedy = self.cost(c, &sim)?.unwrap_or(0) as i64;
            let (work, fan) = if best { self.estimate(c, known[0].1, known[1].1)? } else { (0, 0) };
            *row = (greedy, work, fan);
        }
        let mut used = BTreeSet::new();
        uses(std::slice::from_ref(c), &mut used);
        Ok(crate::sara_plan::Node {
            need,
            gates,
            table,
            uses: used.into_iter().map(|s| s as i64).collect(),
            is_or: matches!(c, Clause::Or(..)),
        })
    }

    /// For one incoming row: the index entries read, and the rows that come out, both in thousandths.  Rough.
    #[cfg(feature = "sara-plan")]
    fn estimate(&self, c: &Clause, e_known: bool, v_known: bool) -> Result<(i64, i64), String> {
        const WIDE: usize = 20_000;
        const ONE: i64 = 1_000;
        let many = |n: usize| n as i64 * ONE;
        Ok(match c {
            Clause::Compare(op, ..) => (0, match op.as_str() { "=" => ONE / 10, "not=" => ONE * 9 / 10, _ => ONE * 3 / 10 }),
            Clause::Not(..) => (ONE, ONE * 9 / 10),
            Clause::Or(..) => (3 * ONE, ONE),
            Clause::Among(_, values) if e_known => (ONE, ONE / 2),
            Clause::Among(_, values) => (many(values.len()), many(values.len())),
            Clause::Every(..) if e_known => (10 * ONE, 10 * ONE),
            Clause::Every(..) => (many(10 * WIDE), many(10 * WIDE)),
            Clause::Pattern(e, a, v, span) => {
                let e_known = matches!(e, Term::Const(_)) || e_known;
                let v_const = match v {
                    Term::Const(v) => Some(v),
                    _ => None,
                };
                let all = || -> Result<usize, String> {
                    Ok(match span {
                        Some((from, to)) => count(self.ave, from, to, WIDE)?,
                        None => self.stats.of(self.ave, a)? as usize,
                    })
                };
                let holding = |vs: &[Value]| -> Result<usize, String> {
                    let key = (a.clone(), vs.to_vec());
                    if let Some(&n) = self.held.borrow().get(&key) {
                        return Ok(n);
                    }
                    let n = self.holding(a, vs, WIDE)?;
                    self.held.borrow_mut().insert(key, n);
                    Ok(n)
                };
                let unique = self.schema.get(a).is_some_and(|p| p.unique());
                match (e_known, v_const) {
                    (true, Some(v)) => (ONE, holding(std::slice::from_ref(v))? as i64 * ONE / all()?.max(1) as i64),
                    (true, None) if v_known => (ONE, ONE / 2),
                    (true, None) => {
                        let each = if self.schema.get(a).is_some_and(|p| p.many()) { 3 * ONE } else { ONE };
                        (ONE, each)
                    }
                    (false, Some(v)) => {
                        let n = many(holding(std::slice::from_ref(v))?);
                        (n, n)
                    }
                    (false, None) if v_known => {
                        let input = match v {
                            Term::Var(s) => self.known.get(s),
                            _ => None,
                        };
                        let n = match input {
                            Some(values) => holding(values)? as i64 * ONE / values.len().max(1) as i64,
                            // a value bound earlier: a guess.  The attribute's average was tried instead and was
                            // worse where a few values have most of the datoms: it hides them
                            None => if unique { ONE } else { 50 * ONE },
                        };
                        (n, n)
                    }
                    (false, None) => {
                        let n = many(all()?);
                        (n, n)
                    }
                }
            }
        })
    }

    /// Calls `k` for each way the clauses hold under `env`; stops when `k` answers true.
    fn run(&self, clauses: &[Clause], env: &mut Env, k: &mut dyn FnMut(&mut Env) -> Result<bool, String>) -> Result<bool, String> {
        #[cfg(feature = "sara-plan")]
        self.entered(clauses);
        let Some((c, rest)) = clauses.split_first() else { return k(env) };
        let get = |t: &Term, env: &Env| match t {
            Term::Var(s) => env[*s].clone(),
            Term::Const(v) => Some(v.clone()),
            Term::Blank => None,
        };
        match c {
            Clause::Compare(op, a, b) => {
                let (Some(a), Some(b)) = (get(a, env), get(b, env)) else { return Err("insufficient bindings".into()) };
                let holds = match op.as_str() {
                    "=" => a == b,
                    "not=" => a != b,
                    "<" => a.compare(&b).is_lt(),
                    ">" => a.compare(&b).is_gt(),
                    "<=" => a.compare(&b).is_le(),
                    _ => a.compare(&b).is_ge(),
                };
                if holds {
                    self.run(rest, env, k)
                } else {
                    Ok(false)
                }
            }
            Clause::Among(s, values) => {
                if env[*s].is_some() {
                    return if values.binary_search(env[*s].as_ref().expect("bound")).is_ok() { self.run(rest, env, k) } else { Ok(false) };
                }
                for v in values {
                    env[*s] = Some(v.clone());
                    if self.run(rest, env, k)? {
                        env[*s] = None;
                        return Ok(true);
                    }
                }
                env[*s] = None;
                Ok(false)
            }
            Clause::Not(_, body) => {
                if self.run(body, &mut env.clone(), &mut |_| Ok(true))? {
                    Ok(false)
                } else {
                    self.run(rest, env, k)
                }
            }
            Clause::Or(_, branches) => {
                for b in branches {
                    let mut inner = env.clone();
                    if self.run(b, &mut inner, &mut |env| self.run(rest, env, k))? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Clause::Every(e, a, v) => {
                let (lo, hi) = match get(e, env) {
                    Some(Value::Int(id)) => (id, id),
                    Some(Value::Vector(_)) => return Err("not implemented: lookup refs".into()),
                    Some(_) => return Ok(false),
                    None => (i64::MIN, i64::MAX),
                };
                for (id, attr, value) in crate::store::datoms(self.eav, lo, hi)? {
                    #[cfg(feature = "sara-plan")]
                    self.pay(crate::learn::ROW)?;
                    let mut inner = env.clone();
                    if unify(e, Value::Int(id), &mut inner)
                        && unify(&Term::Var(*a), edn::kw(&attr), &mut inner)
                        && unify(v, value, &mut inner)
                        && self.run(rest, &mut inner, k)?
                    {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Clause::Pattern(e, a, v, span) => match (get(e, env), get(v, env)) {
                // both ends known: one key says it, however many values the entity has
                (Some(Value::Int(id)), Some(value)) => {
                    VISITED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    #[cfg(feature = "sara-plan")]
                    self.pay(crate::learn::LOOKUP)?;
                    if has(self.eav, id, a, &value)? {
                        self.run(rest, env, k)
                    } else {
                        Ok(false)
                    }
                }
                (Some(Value::Int(id)), None) => {
                    #[cfg(feature = "sara-plan")]
                    self.pay(crate::learn::LOOKUP)?;
                    let values = match span {
                        Some((from, to)) => values_in(self.eav, id, a, from, to)?,
                        None => values_of(self.eav, id, a)?,
                    };
                    for found in values {
                        if self.bind(v, found, env, rest, k)? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                (Some(Value::Vector(_)), _) => Err("not implemented: lookup refs".into()),
                (Some(_), _) => Ok(false),
                (None, Some(value)) => {
                    #[cfg(feature = "sara-plan")]
                    self.pay(crate::learn::LOOKUP)?;
                    for id in holders(self.ave, a, &value)? {
                        if self.bind(e, Value::Int(id), env, rest, k)? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                (None, None) => {
                    let (from, to) = span.clone().unwrap_or_else(|| whole(a));
                    for row in self.ave.range(from.as_slice()..to.as_slice()).map_err(|e| e.to_string())? {
                        let (key, value) = row.map_err(|e| e.to_string())?;
                        let id = crate::store::trailing_eid(key.value());
                        let value = edn::stored(value.value())?;
                        let stop = match e {
                            Term::Var(s) => {
                                env[*s] = Some(Value::Int(id));
                                // `[?x :a ?x]`: the value must then be the entity
                                let stop = match v {
                                    Term::Var(t) if t == s => value == Value::Int(id) && self.run(rest, env, k)?,
                                    _ => self.bind(v, value, env, rest, k)?,
                                };
                                env[*s] = None;
                                stop
                            }
                            _ => self.bind(v, value, env, rest, k)?,
                        };
                        if stop {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
            },
        }
    }

    /// Whether some clause alone narrows the rows to few enough that reading from it is the cheaper way.
    fn selective(&self, clauses: &[Clause]) -> Result<Narrowed, String> {
        let few = setting("RUST_KHANA_SELECTIVE", Self::CAP);
        if few == 0 {
            return Ok(Narrowed::No);
        }
        let mut by_range = Narrowed::No;
        for c in clauses {
            let Clause::Pattern(Term::Var(e), a, v, span) = c else { continue };
            if self.known.contains_key(e) {
                return Ok(Narrowed::ByValue);
            }
            let values = match v {
                Term::Const(v) => Some(std::slice::from_ref(v)),
                Term::Var(s) => self.known.get(s).map(Vec::as_slice),
                Term::Blank => None,
            };
            match (values, span) {
                (Some(values), _) => {
                    if self.holding(a, values, few)? < few {
                        return Ok(Narrowed::ByValue);
                    }
                }
                (None, Some((from, to))) => {
                    if count(self.ave, from, to, few)? < few {
                        by_range = Narrowed::ByRange;
                    }
                }
                (None, None) => {}
            }
        }
        Ok(by_range)
    }

    /// The fewest index entries any one clause starts from: about what the ordinary way reads.
    fn narrowest(&self, clauses: &[Clause]) -> Result<usize, String> {
        let mut best = usize::MAX;
        for c in clauses {
            let Clause::Pattern(_, a, v, span) = c else { continue };
            best = match (v, span) {
                (Term::Const(v), _) => best.min(self.holding(a, std::slice::from_ref(v), best)?),
                (Term::Var(s), _) if self.known.contains_key(s) => best.min(self.holding(a, &self.known[s], best)?),
                (_, Some((from, to))) => best.min(count(self.ave, from, to, best)?),
                _ => best,
            };
        }
        Ok(if best == usize::MAX { 0 } else { best })
    }

    /// The rows that can fall among the first `want` in the order of the variable `by`, read off the index of the
    /// pattern that binds it.  None when the query has no such pattern, another way is cheaper, or the read ran long.
    #[allow(clippy::too_many_arguments)]
    fn ordered(
        &self,
        clauses: &[Clause],
        env: &mut Env,
        find: &[usize],
        by: usize,
        desc: bool,
        want: usize,
    ) -> Result<Option<Rows>, String> {
        if env[by].is_some() || self.known.contains_key(&by) {
            return Ok(None);
        }
        let found = clauses.iter().enumerate().find_map(|(i, c)| match c {
            Clause::Pattern(Term::Var(e), a, Term::Var(v), span) if *v == by && *e != by && env[*e].is_none() => {
                Some((i, *e, a, span.clone()))
            }
            _ => None,
        });
        let Some((at, e, a, span)) = found else { return Ok(None) };
        let narrowed = self.selective(clauses)?;
        if narrowed == Narrowed::ByValue {
            return Ok(None);
        }
        let mut rest = clauses.to_vec();
        rest.remove(at);
        let mut bound: BTreeSet<usize> = (0..env.len()).filter(|&s| env[s].is_some()).collect();
        bound.extend([e, by]);
        let rest = self.plan(rest, bound)?;

        // a cursor on the ordered variable bounds the read itself
        let (from, to) = span.unwrap_or_else(|| whole(a));
        let range = self.ave.range(from.as_slice()..to.as_slice()).map_err(|e| e.to_string())?;
        let mut range: Box<dyn Iterator<Item = _>> = if desc { Box::new(range.rev()) } else { Box::new(range) };
        let mut rows = Rows::new();
        // the value at which there were enough: its whole run is read, for the later order keys
        let mut enough: Option<Value> = None;
        let tried = if narrowed == Narrowed::ByRange { Self::TRY } else { Self::BUDGET };
        let mut budget = setting("RUST_KHANA_BUDGET", tried);
        // asked once, when the budget first runs out (not when the environment fixes it)
        let mut extended = narrowed == Narrowed::ByRange || std::env::var_os("RUST_KHANA_BUDGET").is_some();
        let mut read = 0;
        let ended = loop {
            let Some(row) = range.next() else { break true };
            let (key, value) = row.map_err(|e| e.to_string())?;
            let value = edn::stored(value.value())?;
            if enough.as_ref().is_some_and(|last| last.compare(&value).is_ne()) {
                break true;
            }
            read += 1;
            if read > budget && !extended {
                extended = true;
                budget = budget.max(2 * self.narrowest(&rest)?);
            }
            if read > budget {
                break false;
            }
            env[e] = Some(Value::Int(crate::store::trailing_eid(key.value())));
            env[by] = Some(value.clone());
            self.run(&rest, env, &mut |env| {
                rows.insert(row_of(env, find)?);
                Ok(false)
            })?;
            (env[e], env[by]) = (None, None);
            if enough.is_none() && rows.len() >= want {
                enough = Some(value);
            }
        };
        self.gave_up.set(!ended);
        if std::env::var_os("RUST_KHANA_TRACE").is_some() {
            eprintln!("ordered read: {}", if ended { "done" } else { "gave up" });
        }
        Ok(ended.then_some(rows))
    }

    /// The cost of one step; past the limit the run is given up.
    #[cfg(feature = "sara-plan")]
    fn pay(&self, cost: u64) -> Result<(), String> {
        self.work.set(self.work.get() + cost);
        if self.work.get() > self.limit.get() {
            return Err("uct: over budget".into());
        }
        Ok(())
    }

    /// Unifies `t` with `value` and goes on.
    fn bind(
        &self,
        t: &Term,
        value: Value,
        env: &mut Env,
        rest: &[Clause],
        k: &mut dyn FnMut(&mut Env) -> Result<bool, String>,
    ) -> Result<bool, String> {
        VISITED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        #[cfg(feature = "sara-plan")]
        self.pay(crate::learn::ROW)?;
        match t {
            Term::Var(s) if env[*s].is_none() => {
                env[*s] = Some(value);
                let stop = self.run(rest, env, k);
                env[*s] = None;
                stop
            }
            Term::Var(s) if env[*s].as_ref() != Some(&value) => Ok(false),
            Term::Const(c) if *c != value => Ok(false),
            _ => self.run(rest, env, k),
        }
    }
}

fn row_of(env: &Env, find: &[usize]) -> Result<Vec<Value>, String> {
    find.iter().map(|&s| env[s].clone().ok_or_else(|| "a :find variable is not bound".to_string())).collect()
}

enum Element {
    Var(usize),
    Pull(usize, Vec<pull::Item>),
    Over(usize, Aggregate),
}

#[derive(Clone, Copy)]
enum Aggregate {
    Count,
    CountDistinct,
    Sum,
    Avg,
    Min,
    Max,
}

impl Aggregate {
    fn named(name: &str) -> Option<Aggregate> {
        Some(match name {
            "count" => Aggregate::Count,
            "count-distinct" => Aggregate::CountDistinct,
            "sum" => Aggregate::Sum,
            "avg" => Aggregate::Avg,
            "min" => Aggregate::Min,
            "max" => Aggregate::Max,
            _ => return None,
        })
    }

    /// Over the values of one group, which is not empty.
    fn over(self, values: &[&Value]) -> Result<Value, String> {
        let order = |a: &&&Value, b: &&&Value| a.compare(b).then_with(|| a.cmp(b));
        Ok(match self {
            Aggregate::Count => Value::Int(values.len() as i64),
            Aggregate::CountDistinct => Value::Int(values.iter().collect::<BTreeSet<_>>().len() as i64),
            Aggregate::Min => (*values.iter().min_by(order).expect("a value")).clone(),
            Aggregate::Max => (*values.iter().max_by(order).expect("a value")).clone(),
            Aggregate::Sum => match total(values)? {
                // khana-rkt answers a greater integer, which its host cannot read either
                (n, None) => Value::Int(i64::try_from(n).map_err(|_| "the sum does not fit a long")?),
                (n, Some(d)) => Value::Float(Float(mixed(n, d))),
            },
            Aggregate::Avg => {
                let (n, d) = total(values)?;
                Value::Float(Float(d.map_or(n as f64, |d| mixed(n, d)) / values.len() as f64))
            }
        })
    }
}

/// The two parts of a sum.  Adding a long zero keeps the double as it is, -0.0 too.
fn mixed(longs: i128, doubles: f64) -> f64 {
    if longs == 0 {
        doubles
    } else {
        longs as f64 + doubles
    }
}

/// The longs added exactly, and the doubles (None when there is none).
fn total(values: &[&Value]) -> Result<(i128, Option<f64>), String> {
    let mut longs = 0i128;
    let mut doubles: Option<f64> = None;
    for v in values {
        match v {
            Value::Int(n) => longs += i128::from(*n),
            Value::Float(Float(d)) => doubles = Some(doubles.map_or(*d, |sum| sum + d)),
            other => return Err(format!("a number was expected, not {}", edn::write(other))),
        }
    }
    Ok((longs, doubles))
}

impl Element {
    fn slot(&self) -> usize {
        match self {
            Element::Var(s) | Element::Pull(s, _) | Element::Over(s, _) => *s,
        }
    }
}

fn element(v: &Value, slot_of: &dyn Fn(&Value) -> Result<usize, String>) -> Result<Element, String> {
    let Value::List(call) = v else { return slot_of(v).map(Element::Var) };
    match call.as_slice() {
        [Value::Sym(f), var, pattern] if f == "pull" => Ok(Element::Pull(slot_of(var)?, pull::parse(pattern)?)),
        [Value::Sym(f), var] => match Aggregate::named(f) {
            Some(a) => Ok(Element::Over(slot_of(var)?, a)),
            None => refuse(v),
        },
        _ => refuse(v),
    }
}

/// The rows over the columns as the rows of the :find elements (khana/engine.rkt `run-find`): aggregated by group
/// when there is an aggregate, the group being the other elements' variables.
fn shape(elements: &[Element], columns: &[usize], rows: Rows, puller: &Puller) -> Result<Vec<Vec<Value>>, String> {
    let at = |slot: usize| columns.iter().position(|&c| c == slot).expect("a column");
    let value = |e: &Element, row: &[Value]| match e {
        Element::Pull(s, pattern) => puller.pull(pattern, &row[at(*s)]),
        e => Ok(row[at(e.slot())].clone()),
    };
    if !elements.iter().any(|e| matches!(e, Element::Over(..))) {
        let out = rows
            .iter()
            .map(|row| elements.iter().map(|e| value(e, row)).collect::<Result<Vec<_>, _>>())
            .collect::<Result<Vec<_>, _>>()?;
        // fewer elements than columns (:with): the same row once
        return Ok(if elements.len() == columns.len() {
            out
        } else {
            out.into_iter().collect::<BTreeSet<_>>().into_iter().collect()
        });
    }
    let by: Vec<usize> = elements.iter().filter(|e| !matches!(e, Element::Over(..))).map(|e| at(e.slot())).collect();
    let mut groups: BTreeMap<Vec<Value>, Vec<Vec<Value>>> = BTreeMap::new();
    for row in rows {
        groups.entry(by.iter().map(|&i| row[i].clone()).collect()).or_default().push(row);
    }
    groups
        .values()
        .map(|group| {
            elements
                .iter()
                .map(|e| match e {
                    Element::Over(s, a) => a.over(&group.iter().map(|row| &row[at(*s)]).collect::<Vec<_>>()),
                    e => value(e, &group[0]),
                })
                .collect()
        })
        .collect()
}

/// The parts of `[:find … :in … :where …]` by their keyword.
fn sections(q: &Value) -> Result<BTreeMap<String, Vec<Value>>, String> {
    let mut out: BTreeMap<String, Vec<Value>> = BTreeMap::new();
    let mut at = String::new();
    for item in q.items()? {
        match item {
            Value::Kw(k) if ["find", "with", "in", "where", "order-by", "limit", "offset"].contains(&k.as_str()) => {
                at = k.clone();
                out.entry(at.clone()).or_default();
            }
            Value::Kw(_) if at.is_empty() || at == "find" => return refuse(item),
            other => out.get_mut(&at).ok_or("a query starts with :find")?.push(other.clone()),
        }
    }
    Ok(out)
}

pub fn query(
    schema: &Schema,
    eav: &Eav,
    ave: &Ave,
    #[cfg(feature = "leapfrog")] aev: &Aev,
    stats: &crate::stats::Stats,
    text: &str,
    inputs: &[Value],
    #[cfg(feature = "sara-plan")] learned: &crate::learn::Learned,
) -> Result<Value, String> {
    let parts = sections(&edn::read(text)?)?;
    let part = |k: &str| parts.get(k).map(Vec::as_slice).unwrap_or_default();
    let number = |k: &str| part(k).first().map(Value::int).transpose();

    let mut compiler = Compiler { slots: 0 };
    let mut scope = Scope::new();
    let mut given = Vec::new(); // (slot, value) of the scalar inputs
    let mut clauses = Vec::new();
    let mut rest = inputs.iter();
    for spec in part("in") {
        match spec {
            Value::Sym(s) if s == "$" => {}
            Value::Sym(_) if is_var(spec).is_some() => {
                let value = rest.next().ok_or("an input is missing")?;
                given.push((compiler.slot(&mut scope, is_var(spec).expect("a variable")), value.clone()));
            }
            Value::Vector(v) => match v.as_slice() {
                [name, Value::Sym(dots)] if dots == "..." && is_var(name).is_some() => {
                    let slot = compiler.slot(&mut scope, is_var(name).expect("a variable"));
                    let values = rest.next().ok_or("an input is missing")?.items()?;
                    let distinct: BTreeSet<Value> = values.iter().filter(|v| **v != Value::Nil).cloned().collect();
                    clauses.push(Clause::Among(slot, distinct.into_iter().collect()));
                }
                _ => return refuse(spec),
            },
            other => return refuse(other),
        }
    }
    if rest.next().is_some() {
        return Err("more inputs than :in names".into());
    }
    clauses.extend(compiler.level(&mut scope, part("where"))?);

    let slot_of = |v: &Value| match is_var(v) {
        Some(name) => scope.get(name).copied().ok_or_else(|| format!("{name} is never bound")),
        None => refuse(v),
    };
    let elements = part("find").iter().map(|v| element(v, &slot_of)).collect::<Result<Vec<_>, _>>()?;
    // the columns: the variables of :find and :with, each once; the rows are a set over them
    let mut find: Vec<usize> = Vec::new();
    for slot in elements.iter().map(Element::slot).chain(part("with").iter().map(slot_of).collect::<Result<Vec<_>, _>>()?) {
        if !find.contains(&slot) {
            find.push(slot);
        }
    }
    // [?a :desc ?b :asc]; a variable with no direction goes up
    let mut order: Vec<(usize, bool)> = Vec::new();
    for spec in part("order-by") {
        for item in spec.items()? {
            match item {
                Value::Kw(d) => order.last_mut().ok_or("order-by starts with a variable")?.1 = d == "desc",
                v => {
                    let slot = is_var(v).and_then(|n| scope.get(n));
                    let column = slot.and_then(|s| elements.iter().position(|e| matches!(e, Element::Var(f) if f == s)));
                    order.push((column.ok_or("order-by needs a variable of :find")?, false));
                }
            }
        }
    }

    let mut env: Env = vec![None; compiler.slots];
    let mut bound = BTreeSet::new();
    let mut known = BTreeMap::new();
    for (slot, value) in given {
        env[slot] = Some(value.clone());
        bound.insert(slot);
        known.insert(slot, vec![value]);
    }
    for c in &clauses {
        if let Clause::Among(slot, values) = c {
            known.insert(*slot, values.clone());
        }
    }
    let scalars: BTreeSet<usize> = bound.clone();
    narrow(&mut clauses, &known, &scalars);
    #[allow(unused_mut)]
    let mut db = Db {
        #[cfg(feature = "sara-plan")]
        asked: 0,
        #[cfg(feature = "sara-plan")]
        profile: Default::default(),
        #[cfg(feature = "sara-plan")]
        seen: Default::default(),
        gave_up: Default::default(),
        #[cfg(feature = "sara-plan")]
        work: Default::default(),
        #[cfg(feature = "sara-plan")]
        limit: u64::MAX.into(),
        stats,
        #[cfg(feature = "sara-plan")]
        held: Default::default(),
        schema,
        known,
        eav,
        ave,
    };
    // what a query is known by while it learns, and the planner this run is for (`learn`, `feedback`)
    #[cfg(feature = "sara-plan")]
    let (mode, key, arm) = {
        let mode = std::env::var("RUST_KHANA_PLAN").unwrap_or_default();
        if ["learn", "feedback", "uct"].contains(&mode.as_str()) {
            let key = format!("{text}\n{:?}", db.heaviness(&clauses, &env)?);
            db.asked = learned.asked(&key, db.eav.len().map_err(|e| e.to_string())?, stats.changed());
            let arm = match mode.as_str() {
                "learn" => Some(learned.arm(&key)?),
                "feedback" => Some(crate::learn::FEEDBACK),
                _ => None,
            };
            (mode, key, arm)
        } else {
            (mode, String::new(), None)
        }
    };
    #[cfg(feature = "sara-plan")]
    let skip_ordered = !key.is_empty() && learned.ordered_gave_up(&key);
    #[cfg(not(feature = "sara-plan"))]
    let skip_ordered = false;
    let (limit, offset) = (number("limit")?, number("offset")?.unwrap_or(0));
    // nil binds to nothing: a nil input leaves no row (khana/engine.rkt `bind-value`)
    let mut rows = Rows::new();
    if !env.contains(&Some(Value::Nil)) {
        // an aggregate needs every row; with :with, rows that are one in the answer would count towards the limit
        let aggregated = elements.iter().any(|e| matches!(e, Element::Over(..)));
        let early = match (order.first(), limit) {
            (Some(&(column, desc)), Some(limit)) if !skip_ordered && limit >= 0 && !aggregated && part("with").is_empty() => {
                let want = (offset.max(0) as usize).saturating_add(limit as usize);
                db.ordered(&clauses, &mut env, &find, elements[column].slot(), desc, want)?
            }
            _ => None,
        };
        #[cfg(feature = "sara-plan")]
        if db.gave_up.get() && !key.is_empty() {
            learned.gave_up(&key);
        }
        // what was spent reading in order is not the planner's
        #[cfg(feature = "sara-plan")]
        db.work.set(0);
        #[cfg(feature = "leapfrog")]
        let early = match early {
            None if {
                #[cfg(feature = "sara-plan")]
                let asked = arm == Some(crate::learn::LEAPFROG) || mode == "leapfrog";
                #[cfg(not(feature = "sara-plan"))]
                let asked = std::env::var("RUST_KHANA_PLAN").as_deref() == Ok("leapfrog");
                asked
            } =>
            {
                let joined = db.leapfrog(aev, &clauses, &mut env, &find)?;
                if std::env::var_os("RUST_KHANA_TRACE").is_some() {
                    eprintln!("leapfrog: {}", if joined.is_some() { "joined" } else { "not this query" });
                }
                joined
            }
            early => early,
        };
        rows = match early {
            Some(rows) => rows,
            None => {
                #[cfg(feature = "sara-plan")]
                let searched = match arm {
                    Some(arm) => Some(db.learned_run(learned, &key, arm, &clauses, &bound, &env, &find)?),
                    None if mode == "uct" => Some(db.uct(learned, &key, &clauses, &bound, &env, &find)?),
                    None => None,
                };
                #[cfg(not(feature = "sara-plan"))]
                let searched: Option<Rows> = None;
                match searched {
                    Some(rows) => rows,
                    None => {
                        let plan = db.plan(clauses, bound)?;
                        let mut rows = Rows::new();
                        db.run(&plan, &mut env, &mut |env| {
                            rows.insert(row_of(env, &find)?);
                            Ok(false)
                        })?;
                        rows
                    }
                }
            }
        };
    }

    #[cfg(feature = "sara-plan")]
    if let Some(arm) = arm {
        learned.finish(&key, arm, db.work.get());
    }

    let puller = Puller { schema, eav, ave };
    let pulls = elements.iter().any(|e| matches!(e, Element::Pull(..)));
    let ordered = !order.is_empty() || limit.is_some() || offset > 0 || pulls;
    let mut rows = shape(&elements, &find, rows, &puller)?;
    rows.sort_by(|a, b| {
        order
            .iter()
            .map(|&(i, desc)| if desc { b[i].compare(&a[i]) } else { a[i].compare(&b[i]) })
            .find(|o| o.is_ne())
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    let rows = rows
        .into_iter()
        .skip(offset.max(0) as usize)
        .take(limit.filter(|&n| n >= 0).map_or(usize::MAX, |n| n as usize))
        .map(Value::Vector)
        .collect();
    Ok(if ordered { Value::List(rows) } else { Value::Set(rows) })
}
