//! How many datoms an attribute has, for the planners' guesses.  Counted when first
//! asked and kept in memory; counted again once a fifth as much has been written, so writes pay nothing for them.

use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;

use redb::ReadableTable;

use crate::store::after;

#[derive(Default)]
pub struct Stats {
    /// datoms added and retracted since the file was opened
    changed: AtomicU64,
    /// by attribute: what was counted, and `changed` then
    kept: Mutex<HashMap<String, (u64, u64)>>,
}

impl Stats {
    #[cfg(feature = "sara-plan")]
    pub fn changed(&self) -> u64 {
        self.changed.load(Ordering::Relaxed)
    }

    pub fn wrote(&self, datoms: u64) {
        self.changed.fetch_add(datoms, Ordering::Relaxed);
    }

    pub fn of(&self, ave: &impl ReadableTable<&'static [u8], &'static str>, a: &str) -> Result<u64, String> {
        let now = self.changed.load(Ordering::Relaxed);
        let mut kept = self.kept.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(&(datoms, then)) = kept.get(a) {
            if now - then <= datoms / 5 + 100 {
                return Ok(datoms);
            }
        }
        let mut from = a.as_bytes().to_vec();
        from.push(0);
        let to = after(&from);
        let mut datoms = 0;
        for row in ave.range(from.as_slice()..to.as_slice()).map_err(|e| e.to_string())? {
            row.map_err(|e| e.to_string())?;
            datoms += 1;
        }
        kept.insert(a.to_string(), (datoms, now));
        Ok(datoms)
    }
}
