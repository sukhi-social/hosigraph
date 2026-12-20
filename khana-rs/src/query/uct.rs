//! UCT (Kocsis and Szepesvari 2006) over the order of a query's clauses, as SkinnerDB uses it for join orders
//! (Trummer et al. 2019), but one order to a run: a query asked again and again grows a tree of "after these
//! clauses, that one".  Each run walks down it, picking by UCB1 (plan.sara's `choose`), adds one node where it
//! first meets a clause not tried there, finishes as greedy would, and writes what the run read to every node it
//! passed.  A run that reads several times what the best order read is given up and the best order runs instead,
//! so a bad order costs a bounded amount.
//!
//! Only the clauses of the top level are searched; the bodies of `not` and `or-join` are ordered by greedy.

use std::collections::BTreeSet;

use super::{row_of, uses, Clause, Db, Env, Rows, Term};
use crate::learn::Learned;

/// A run is given up past this many times the best order's reads (and never below `FLOOR`).
pub(super) const PATIENCE: u64 = 4;
pub(super) const FLOOR: u64 = 3_000;
pub(super) const OVER: &str = "uct: over budget";

impl Db<'_> {
    pub(super) fn uct(
        &self,
        learned: &Learned,
        text: &str,
        clauses: &[Clause],
        bound: &BTreeSet<usize>,
        env: &Env,
        find: &[usize],
    ) -> Result<Rows, String> {
        let best = learned.best(text);
        // the first runs are greedy's: a query asked once or twice is not worth a search
        let (order, path) = if self.asked <= crate::learn::WARMUP {
            (self.greedy(clauses, bound.clone())?, Vec::new())
        } else {
            self.descend(learned, text, clauses, bound)?
        };
        let limit = best.as_ref().map_or(u64::MAX, |b| b.1.saturating_mul(PATIENCE).max(FLOOR));
        match self.attempt(learned, text, clauses, &order, bound, env, find, limit) {
            Ok(rows) => {
                learned.backup(text, &path, self.work.get(), Some(&order));
                Ok(rows)
            }
            Err(e) if e == OVER => {
                if std::env::var_os("RUST_KHANA_TRACE").is_some() {
                    eprintln!("uct: given up past {limit} reads");
                }
                learned.backup(text, &path, limit, None);
                let (order, _) = best.expect("a limit comes from a best order");
                let rows = self.attempt(learned, text, clauses, &order, bound, env, find, u64::MAX)?;
                // the data may have grown: this is what the best order reads now
                learned.backup(text, &[], self.work.get(), Some(&order));
                Ok(rows)
            }
            Err(e) => Err(e),
        }
    }

    /// One order, run from the start, stopping with `OVER` past a cost of `limit`.  What each clause let through
    /// is learned, whether the run ended or not.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn attempt(
        &self,
        learned: &Learned,
        text: &str,
        clauses: &[Clause],
        order: &[usize],
        bound: &BTreeSet<usize>,
        env: &Env,
        find: &[usize],
        limit: u64,
    ) -> Result<Rows, String> {
        if order.len() < clauses.len() {
            return Err("insufficient bindings".into());
        }
        let mut bound = bound.clone();
        let mut plan = Vec::new();
        // for each place of the plan: the clause, and which of its ends are known when it runs
        let mut places = Vec::new();
        for &i in order {
            if let Clause::Pattern(e, _, v, _) = &clauses[i] {
                let known = |t: &Term| matches!(t, Term::Const(_)) || matches!(t, Term::Var(s) if bound.contains(s));
                places.push(Some((i, (known(e) as usize) << 1 | known(v) as usize)));
            } else {
                places.push(None);
            }
            plan.push(match &clauses[i] {
                Clause::Not(join, body) => Clause::Not(join.clone(), self.plan(body.clone(), bound.clone())?),
                Clause::Or(join, branches) => {
                    let branches = branches.iter().map(|b| self.plan(b.clone(), bound.clone())).collect::<Result<_, _>>()?;
                    Clause::Or(join.clone(), branches)
                }
                c => c.clone(),
            });
            uses(std::slice::from_ref(&clauses[i]), &mut bound);
        }
        self.work.set(0);
        self.limit.set(limit);
        self.profile(&plan);
        let mut rows = Rows::new();
        let ran = self.run(&plan, &mut env.clone(), &mut |env| {
            rows.insert(row_of(env, find)?);
            Ok(false)
        });
        self.limit.set(u64::MAX);
        let entered = self.profiled();
        let seen: Vec<_> =
            places.iter().enumerate().filter_map(|(p, at)| at.map(|at| (at, (entered[p], entered[p + 1])))).collect();
        learned.saw(text, &seen);
        ran.map(|_| rows)
    }

    /// The clauses that may come next, the cheapest first.  A filter that can run is taken at once, and after the
    /// first clause one that shares a variable comes before one that would multiply the rows.
    fn next(&self, clauses: &[Clause], left: &[usize], bound: &BTreeSet<usize>, first: bool) -> Result<Vec<usize>, String> {
        let mut can = Vec::new();
        for &i in left {
            if let Some(cost) = self.cost(&clauses[i], bound)? {
                if matches!(clauses[i], Clause::Compare(..) | Clause::Not(..)) {
                    return Ok(vec![i]);
                }
                can.push((cost, i));
            }
        }
        if can.is_empty() {
            // as greedy: an or-join binds its variables itself
            return Ok(left.iter().copied().find(|&i| matches!(clauses[i], Clause::Or(..))).into_iter().collect());
        }
        let tied = |i: usize| {
            let mut used = BTreeSet::new();
            uses(std::slice::from_ref(&clauses[i]), &mut used);
            used.iter().any(|s| bound.contains(s))
        };
        if !first && can.iter().any(|&(_, i)| tied(i)) {
            can.retain(|&(_, i)| tied(i));
        }
        can.sort();
        Ok(can.into_iter().map(|c| c.1).collect())
    }

    /// An order, and the nodes of the tree it went through (each the clauses up to a choice).
    #[allow(clippy::type_complexity)]
    fn descend(
        &self,
        learned: &Learned,
        text: &str,
        clauses: &[Clause],
        bound: &BTreeSet<usize>,
    ) -> Result<(Vec<usize>, Vec<Vec<usize>>), String> {
        let mut bound = bound.clone();
        let mut left: Vec<usize> = (0..clauses.len()).collect();
        let (mut order, mut path) = (Vec::new(), Vec::new());
        let mut in_tree = true;
        while !left.is_empty() {
            let can = self.next(clauses, &left, &bound, order.is_empty())?;
            let Some(&cheapest) = can.first() else { return Err("insufficient bindings".into()) };
            let mut i = cheapest;
            if in_tree && can.len() > 1 {
                let arms = learned.children(text, &order, &can);
                let visits = arms.iter().map(|a| a.0).sum::<i64>() + 1;
                let at = crate::sara_plan::choose(visits, &arms)?;
                i = can[at];
                in_tree = arms[at].0 > 0;
                let mut node = order.clone();
                node.push(i);
                path.push(node);
            }
            order.push(i);
            left.retain(|&x| x != i);
            uses(std::slice::from_ref(&clauses[i]), &mut bound);
        }
        Ok((order, path))
    }
}
