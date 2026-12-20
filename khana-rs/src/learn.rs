//! What queries have done, so that the next run of one does better (RUST_KHANA_PLAN=learn, feedback, uct).  In
//! memory only: a restart begins again.  The choice among planners is plan.sara's `choose`.
//!
//! A query is known by its text and by how heavy its inputs are.  From a run is learned:
//! - what it cost, by the kind of step (`ROW`, `LOOKUP`, `SEEK`), not only how many
//! - for each clause, how many rows came out for each that went in
//! - that reading in order for `:limit` gave up
//! and how often it is asked and how much has been written since decide when to try and when to forget.

use std::collections::HashMap;
use std::sync::{Mutex, MutexGuard};

/// The price of a step, about in proportion to its time on the made-up data of the bench: a row of a scan 0.05
/// microseconds, a lookup by one key 0.15, a seek of `leapfrog` 0.4.
pub const ROW: u64 = 1;
pub const LOOKUP: u64 = 3;
#[cfg(feature = "leapfrog")]
pub const SEEK: u64 = 8;

/// The planners `learn` tries, in the order they are first tried; leapfrog only when it is built.
pub const GREEDY: usize = 0;
pub const BEST: usize = 1;
pub const RANK: usize = 2;
pub const FEEDBACK: usize = 3;
#[cfg(feature = "leapfrog")]
pub const LEAPFROG: usize = 4;
const ARMS: usize = if cfg!(feature = "leapfrog") { 5 } else { 4 };

/// More queries than this and everything is forgotten.
const QUERIES: usize = 1_000;
/// A tree of the search this big is grown again.
const NODES: usize = 4_096;
/// More than this is all the same to the choice (it keeps the arithmetic in an i64).
const MOST: i64 = 1_000_000_000_000;
/// A query asked fewer times than this is not worth trying things on: it runs as greedy would.
pub const WARMUP: i64 = 3;

/// For a clause (by its place in the query) with its ends known or not: (rows in, rows out).
pub type Seen = HashMap<(usize, usize), (u64, u64)>;

#[derive(Default)]
struct Query {
    runs: i64,
    ran: [i64; ARMS],
    /// the cost, an average that leans to the last runs
    cost: [i64; ARMS],
    /// the orders each planner gave, by the shape of what was to be ordered
    orders: [HashMap<String, Vec<usize>>; ARMS],
    seen: Seen,
    /// something was seen for the first time since `learn` last tried `feedback`
    news: bool,
    /// by the clauses up to a choice: (runs through it, their costs added up)
    nodes: HashMap<Vec<usize>, (i64, i64)>,
    /// the order of the tree search that cost least, and what it cost the last time
    best: Option<(Vec<usize>, u64)>,
    ordered_gave_up: bool,
    /// datoms written to the file when this was begun
    since: u64,
}

#[derive(Default)]
pub struct Learned(Mutex<HashMap<String, Query>>, pub crate::stats::Stats);

impl Learned {
    fn queries(&self) -> MutexGuard<'_, HashMap<String, Query>> {
        self.0.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn with<T: Default>(&self, key: &str, f: impl FnOnce(&mut Query) -> T) -> T {
        self.queries().get_mut(key).map(f).unwrap_or_default()
    }

    /// Counts a run of the query, and forgets what was learned of it once a fifth of the file's `datoms` has been
    /// written since: the answer is how many times it has been asked.
    pub fn asked(&self, key: &str, datoms: u64) -> i64 {
        let written = self.1.changed();
        let mut all = self.queries();
        if all.len() >= QUERIES && !all.contains_key(key) {
            all.clear();
        }
        let q = all.entry(key.to_string()).or_insert_with(|| Query { since: written, ..Default::default() });
        if written - q.since > datoms / 5 + 100 {
            *q = Query { since: written, runs: q.runs, ..Default::default() };
        }
        q.runs += 1;
        q.runs
    }

    /// The planner for this run of the query.
    pub fn arm(&self, key: &str) -> Result<usize, String> {
        // What `feedback` made with less to go on says little of what it would make now, so it is tried again
        // while there is news.  That ends: there are four things to see of each clause.
        let again = self.with(key, |q| {
            let again = q.runs > WARMUP && q.news && q.ran[FEEDBACK] > 0;
            if again {
                (q.news, q.ran[FEEDBACK]) = (false, 0);
            }
            again
        });
        if again {
            return Ok(FEEDBACK);
        }
        let (runs, arms) = self.with(key, |q| (q.runs, q.ran.into_iter().zip(q.cost).collect::<Vec<_>>()));
        if runs <= WARMUP {
            return Ok(GREEDY);
        }
        crate::sara_plan::choose(runs - WARMUP, &arms)
    }

    /// The planner of clause orders (not leapfrog) that has cost least, and what it costs.
    pub fn cheapest(&self, key: &str) -> Option<(usize, u64)> {
        self.with(key, |q| (0..=FEEDBACK).filter(|&a| q.ran[a] > 0).map(|a| (a, q.cost[a] as u64)).min_by_key(|a| a.1))
    }

    pub fn finish(&self, key: &str, arm: usize, cost: u64) {
        self.with(key, |q| {
            let cost = i64::try_from(cost).unwrap_or(MOST).min(MOST);
            q.cost[arm] = if q.ran[arm] == 0 { cost } else { (q.cost[arm] * 3 + cost) / 4 };
            q.ran[arm] += 1;
        })
    }

    pub fn order(&self, key: &str, arm: usize, shape: &str) -> Option<Vec<usize>> {
        self.with(key, |q| q.orders[arm].get(shape).cloned())
    }

    pub fn keep(&self, key: &str, arm: usize, shape: String, order: &[usize]) {
        self.with(key, |q| {
            q.orders[arm].insert(shape, order.to_vec());
        })
    }

    pub fn seen(&self, key: &str) -> Seen {
        self.with(key, |q| q.seen.clone())
    }

    /// What a run saw of its clauses.
    pub fn saw(&self, key: &str, rows: &[((usize, usize), (u64, u64))]) {
        self.with(key, |q| {
            let mut new = false;
            for &(at, (into, out)) in rows.iter().filter(|r| r.1 .0 > 0) {
                new |= q.seen.insert(at, (into, out)).is_none();
            }
            // an order made from guesses is made again now that there is more than guesses
            if new {
                q.orders[FEEDBACK].clear();
                q.news = true;
            }
        })
    }

    pub fn ordered_gave_up(&self, key: &str) -> bool {
        self.with(key, |q| q.ordered_gave_up)
    }

    pub fn gave_up(&self, key: &str) {
        self.with(key, |q| q.ordered_gave_up = true)
    }

    pub fn best(&self, key: &str) -> Option<(Vec<usize>, u64)> {
        self.with(key, |q| q.best.clone())
    }

    /// For each clause that may follow `prefix`: (runs through it, the cost of one, on average).
    pub fn children(&self, key: &str, prefix: &[usize], next: &[usize]) -> Vec<(i64, i64)> {
        let all = self.queries();
        let mut node = prefix.to_vec();
        next.iter()
            .map(|&i| {
                node.push(i);
                let found = all.get(key).and_then(|q| q.nodes.get(&node));
                node.pop();
                found.map_or((0, 0), |&(n, total)| (n, total / n))
            })
            .collect()
    }

    /// Writes what a run cost to the nodes it went through.  `order`: the order, when it ran to its end.
    pub fn backup(&self, key: &str, path: &[Vec<usize>], cost: u64, order: Option<&[usize]>) {
        self.with(key, |q| {
            if q.nodes.len() >= NODES {
                q.nodes.clear();
            }
            let capped = i64::try_from(cost).unwrap_or(MOST).min(MOST);
            for node in path {
                let (n, total) = q.nodes.entry(node.clone()).or_default();
                *n += 1;
                *total = total.saturating_add(capped);
            }
            if let Some(order) = order {
                if q.best.as_ref().is_none_or(|(o, c)| cost < *c || o.as_slice() == order) {
                    q.best = Some((order.to_vec(), cost));
                }
            }
        })
    }
}
