//! What queries have read under each planner, so that the one that reads less is used (RUST_KHANA_PLAN=learn).
//! In memory only: a restart begins again.  The choice itself is plan.sara's `choose`.

use std::collections::HashMap;
use std::sync::{Mutex, MutexGuard};

/// More queries than this and everything is forgotten.
const QUERIES: usize = 1_000;

#[derive(Default)]
struct Query {
    runs: i64,
    ran: [i64; 2],
    /// index entries read, an average that leans to the last runs
    reads: [i64; 2],
    /// the orders each planner gave, by the shape of what was to be ordered: they are not made again
    orders: [HashMap<String, Vec<usize>>; 2],
}

#[derive(Default)]
pub struct Learned(Mutex<HashMap<String, Query>>);

impl Learned {
    fn queries(&self) -> MutexGuard<'_, HashMap<String, Query>> {
        self.0.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// The planner for this run of the query.
    pub fn start(&self, text: &str) -> Result<usize, String> {
        let mut all = self.queries();
        if all.len() >= QUERIES && !all.contains_key(text) {
            all.clear();
        }
        let q = all.entry(text.to_string()).or_default();
        q.runs += 1;
        let arm = crate::sara_plan::choose(q.runs, q.ran, q.reads)?;
        // the other one is tried again: its orders are made from what the data is now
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
            let reads = i64::try_from(reads).unwrap_or(i64::MAX / 4).min(i64::MAX / 4);
            q.reads[arm] = if q.ran[arm] == 0 { reads } else { (q.reads[arm] * 3 + reads) / 4 };
            q.ran[arm] += 1;
        }
    }
}
