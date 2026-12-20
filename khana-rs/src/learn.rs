//! What queries have read under each planner, so that the one that reads less is used (RUST_KHANA_PLAN=learn).
//! In memory only: a restart begins again.  The choice itself is plan.sara's `choose`.

use std::collections::HashMap;
use std::sync::{Mutex, MutexGuard};

/// More queries than this and everything is forgotten.
const QUERIES: usize = 1_000;

/// greedy, best, rank, and leapfrog when it is built: the planners in the order they are first tried.
#[cfg(feature = "leapfrog")]
pub const LEAPFROG: usize = 3;
const ARMS: usize = if cfg!(feature = "leapfrog") { 4 } else { 3 };

/// More than this is all the same to the choice (it keeps the arithmetic in an i64).
const MOST: i64 = 1_000_000_000_000;

#[derive(Default)]
struct Query {
    runs: i64,
    ran: [i64; ARMS],
    /// index entries read, an average that leans to the last runs
    reads: [i64; ARMS],
    /// the orders each planner gave, by the shape of what was to be ordered: they are not made again
    orders: [HashMap<String, Vec<usize>>; ARMS],
}

/// A tree this big, or this old, is grown again: the data may have changed.
const NODES: usize = 4_096;
const RUNS: u64 = 4_096;

/// What the tree search (`uct`) has found out about a query.
#[derive(Default)]
struct Search {
    runs: u64,
    /// by the clauses up to a choice: (runs through it, the reads of those runs added up)
    nodes: HashMap<Vec<usize>, (i64, i64)>,
    /// the order that read least, and what it read the last time
    best: Option<(Vec<usize>, u64)>,
}

#[derive(Default)]
pub struct Learned(Mutex<HashMap<String, Query>>, Mutex<HashMap<String, Search>>, pub crate::stats::Stats);

impl Learned {
    fn queries(&self) -> MutexGuard<'_, HashMap<String, Query>> {
        self.0.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn searches(&self) -> MutexGuard<'_, HashMap<String, Search>> {
        self.1.lock().unwrap_or_else(|e| e.into_inner())
    }

    pub fn best(&self, text: &str) -> Option<(Vec<usize>, u64)> {
        self.searches().get(text)?.best.clone()
    }

    /// For each clause that may follow `prefix`: (runs through it, the reads of one, on average).
    pub fn children(&self, text: &str, prefix: &[usize], next: &[usize]) -> Vec<(i64, i64)> {
        let all = self.searches();
        let mut key = prefix.to_vec();
        next.iter()
            .map(|&i| {
                key.push(i);
                let node = all.get(text).and_then(|s| s.nodes.get(&key));
                key.pop();
                node.map_or((0, 0), |&(n, total)| (n, total / n))
            })
            .collect()
    }

    /// Writes what a run read to the nodes it went through.  `order`: the order, when it ran to its end.
    pub fn backup(&self, text: &str, path: &[Vec<usize>], reads: u64, order: Option<&[usize]>) {
        let mut all = self.searches();
        if all.len() >= QUERIES && !all.contains_key(text) {
            all.clear();
        }
        let s = all.entry(text.to_string()).or_default();
        s.runs += 1;
        if s.runs % RUNS == 0 || s.nodes.len() >= NODES {
            s.nodes.clear();
        }
        let capped = i64::try_from(reads).unwrap_or(MOST).min(MOST);
        for node in path {
            let (n, total) = s.nodes.entry(node.clone()).or_default();
            *n += 1;
            *total = total.saturating_add(capped);
        }
        if let Some(order) = order {
            if s.best.as_ref().is_none_or(|(o, r)| reads < *r || o.as_slice() == order) {
                s.best = Some((order.to_vec(), reads));
            }
        }
    }

    /// The planner for this run of the query.
    pub fn start(&self, text: &str) -> Result<usize, String> {
        let mut all = self.queries();
        if all.len() >= QUERIES && !all.contains_key(text) {
            all.clear();
        }
        let q = all.entry(text.to_string()).or_default();
        q.runs += 1;
        let arms: Vec<(i64, i64)> = q.ran.into_iter().zip(q.reads).collect();
        let arm = crate::sara_plan::choose(q.runs, &arms)?;
        // now and then the orders are made again, from what the data is now
        if q.runs % 64 == 0 {
            q.orders = Default::default();
        }
        Ok(arm)
    }

    pub fn order(&self, text: &str, arm: usize, shape: &str) -> Option<Vec<usize>> {
        self.queries().get(text)?.orders[arm].get(shape).cloned()
    }

    pub fn keep(&self, text: &str, arm: usize, shape: String, order: &[usize]) {
        if let Some(q) = self.queries().get_mut(text) {
            q.orders[arm].insert(shape, order.to_vec());
        }
    }

    pub fn finish(&self, text: &str, arm: usize, reads: u64) {
        if let Some(q) = self.queries().get_mut(text) {
            let reads = i64::try_from(reads).unwrap_or(MOST).min(MOST);
            q.reads[arm] = if q.ran[arm] == 0 { reads } else { (q.reads[arm] * 3 + reads) / 4 };
            q.ran[arm] += 1;
        }
    }
}
