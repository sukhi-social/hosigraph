//! The C door of sara/hosi/impl/plan.sara.  Values cross as a flat run of int64: a list is its length and then its
//! items, a tuple its parts, an Int is `0, value` (the form for numbers that fit).

use std::ffi::{c_char, CStr};

type Planner = unsafe extern "C" fn(*const i64, usize, *mut *mut i64, *mut usize, *mut c_char, usize) -> i32;

extern "C" {
    fn SaraPlan_planGreedy(i: *const i64, n: usize, o: *mut *mut i64, on: *mut usize, e: *mut c_char, cap: usize) -> i32;
    fn SaraPlan_planBest(i: *const i64, n: usize, o: *mut *mut i64, on: *mut usize, e: *mut c_char, cap: usize) -> i32;
    fn SaraPlan_planRank(i: *const i64, n: usize, o: *mut *mut i64, on: *mut usize, e: *mut c_char, cap: usize) -> i32;
    fn SaraPlan_choose(i: *const i64, n: usize, o: *mut *mut i64, on: *mut usize, e: *mut c_char, cap: usize) -> i32;
    fn SaraPlan_free(p: *mut i64);
}

/// One clause, as plan.sara describes it.  A variable is its slot; -1 is always known, -2 never.
pub struct Node {
    pub need: Vec<i64>,
    pub gates: (i64, i64),
    /// (greedy cost, work, fan) for the gates (A, B) known = 00, 01, 10, 11
    pub table: [(i64, i64, i64); 4],
    pub uses: Vec<i64>,
    pub is_or: bool,
}

fn int(v: i64, out: &mut Vec<i64>) {
    out.extend([0, v]);
}

fn ints(vs: &[i64], out: &mut Vec<i64>) {
    out.push(vs.len() as i64);
    vs.iter().for_each(|&v| int(v, out));
}

/// Which planner runs a query next, from what each has run and read: plan.sara's `choose`.
pub fn choose(runs: i64, arms: &[(i64, i64)]) -> Result<usize, String> {
    let mut wire = Vec::new();
    int(runs, &mut wire);
    wire.push(arms.len() as i64);
    for &(ran, reads) in arms {
        int(ran, &mut wire);
        int(reads, &mut wire);
    }
    let answer = call(SaraPlan_choose, &wire)?;
    answer.get(1).map(|&v| v as usize).ok_or_else(|| "the sara planner: an empty answer".into())
}

fn call(planner: Planner, wire: &[i64]) -> Result<Vec<i64>, String> {
    let (mut out, mut len) = (std::ptr::null_mut(), 0usize);
    let mut err = [0 as c_char; 512];
    // SAFETY: the run is as the C header says, and `out` is freed once, after it is copied
    unsafe {
        if planner(wire.as_ptr(), wire.len(), &mut out, &mut len, err.as_mut_ptr(), err.len()) != 0 {
            return Err(format!("the sara planner: {}", CStr::from_ptr(err.as_ptr()).to_string_lossy()));
        }
        let answer = std::slice::from_raw_parts(out, len).to_vec();
        SaraPlan_free(out);
        Ok(answer)
    }
}

/// The indices (from 0) of `nodes` in running order; fewer than all of them: nothing more could run.
pub enum How {
    Greedy,
    Best,
    Rank,
}

pub fn order(nodes: &[Node], bound: &[i64], how: How) -> Result<Vec<usize>, String> {
    let mut wire = vec![nodes.len() as i64];
    for n in nodes {
        ints(&n.need, &mut wire);
        int(n.gates.0, &mut wire);
        int(n.gates.1, &mut wire);
        wire.push(n.table.len() as i64);
        for (greedy, work, fan) in n.table {
            [greedy, work, fan].into_iter().for_each(|v| int(v, &mut wire));
        }
        ints(&n.uses, &mut wire);
        int(n.is_or as i64, &mut wire);
    }
    ints(bound, &mut wire);
    let planner: Planner = match how {
        How::Greedy => SaraPlan_planGreedy,
        How::Best => SaraPlan_planBest,
        How::Rank => SaraPlan_planRank,
    };
    let answer = call(planner, &wire)?;
    Ok(answer.get(1..).unwrap_or_default().chunks(2).map(|c| c[1] as usize - 1).collect())
}
