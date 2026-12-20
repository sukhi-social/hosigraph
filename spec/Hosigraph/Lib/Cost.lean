/-
# What `highestIn` costs (CSLib's `TimeM`)

docs/guide/queries.md, "`highestIn`": "the newest *n* of some keys" walks a short run for each key and merges them; "what
it costs is one seek for each key and one for each fact it gives, and so it does not depend on how many notes
those keys have".  Walking `highest` and dropping what is not the keys' "costs a read for every fact newer than
the last one that passes: nothing when the keys are busy, the whole attribute when they are quiet".

Both, counted with CSLib's `TimeM` (one unit: a seek, or a step of a cursor to the next fact).  A fact is its
place in the order (a number; the order value and the id in one); each key's facts are a run, newest first.

A key given twice is one run (Datalevin's `highestIn` takes the keys `distinct` too).

* `highestIn_time`: `highestIn` costs at most (number of keys) + n, whatever the runs hold.  This is the cost in
  this model: one seek per distinct key, and one cursor step per fact given.  It does not bound what a backend does
  beyond that; Datalevin's `keyedSeekBody`, for one, seeks again with a larger batch when rows tied on the order
  value are all left behind by the cursor, so it can make more seeks than this.
* `highestIn_top`: and it gives the newest n: newest first, as many as there are up to n (`min n` of the keys'
  facts: a short page only when the keys have fewer), and every fact of the keys it does not give is older than
  every one it gives.
* `walk_quiet`: walking the attribute and filtering costs at least the number of the other keys' facts newer than
  the keys' newest: with quiet keys, the whole attribute.
-/
import Cslib.Algorithms.Lean.TimeM
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Dedup

namespace Lib.Cost
open Cslib.Algorithms.Lean

/-- The heads of the runs. -/
def heads (rs : List (List Nat)) : List Nat := rs.filterMap List.head?

/-- Take `m` off the first run that starts with it. -/
def popMax : List (List Nat) → Nat → List (List Nat)
  | [], _ => []
  | [] :: rs, m => [] :: popMax rs m
  | (x :: r) :: rs, m => if x = m then r :: rs else (x :: r) :: popMax rs m

/-- Merge the runs, newest first, up to `n` facts: one step of a cursor for each fact given. -/
def merge : Nat → List (List Nat) → TimeM ℕ (List Nat)
  | 0, _ => ⟨[], 0⟩
  | n + 1, rs => match (heads rs).max? with
    | none => ⟨[], 0⟩
    | some m => let r := merge n (popMax rs m); ⟨m :: r.ret, r.time + 1⟩

/-- One seek for each key, a key given twice taken once. -/
def seekAll {K : Type} [DecidableEq K] (idx : K → List Nat) (keys : List K) : TimeM ℕ (List (List Nat)) :=
  ⟨keys.dedup.map idx, keys.dedup.length⟩

def highestIn {K : Type} [DecidableEq K] (idx : K → List Nat) (keys : List K) (n : Nat) : TimeM ℕ (List Nat) :=
  seekAll idx keys >>= merge n

/-! ## The cost -/

theorem merge_time (n : Nat) (rs : List (List Nat)) : (merge n rs).time = (merge n rs).ret.length := by
  induction n generalizing rs with
  | zero => rfl
  | succ n ih =>
    simp only [merge]
    split
    · rfl
    · simp [ih]

theorem merge_length (n : Nat) (rs : List (List Nat)) : (merge n rs).ret.length ≤ n := by
  induction n generalizing rs with
  | zero => simp [merge]
  | succ n ih =>
    simp only [merge]
    split
    · simp
    · simpa using ih _

/-- `highestIn` costs one seek per distinct key and one step per fact given: at most keys + n. -/
theorem highestIn_time {K : Type} [DecidableEq K] (idx : K → List Nat) (keys : List K) (n : Nat) :
    (highestIn idx keys n).time = keys.dedup.length + (highestIn idx keys n).ret.length ∧
      (highestIn idx keys n).time ≤ keys.length + n := by
  have h1 : (highestIn idx keys n).time = keys.dedup.length + (merge n (keys.dedup.map idx)).time := rfl
  have h2 : (highestIn idx keys n).ret = (merge n (keys.dedup.map idx)).ret := rfl
  rw [h1, h2, merge_time]
  exact ⟨rfl, Nat.add_le_add (List.dedup_sublist keys).length_le (merge_length _ _)⟩

/-! ## What it gives -/

/-- Each run newest first. -/
def Runs (rs : List (List Nat)) : Prop := ∀ r ∈ rs, r.Pairwise (· ≥ ·)

theorem popMax_perm {rs : List (List Nat)} {m : Nat} (hm : m ∈ heads rs) :
    rs.flatten.Perm (m :: (popMax rs m).flatten) := by
  induction rs with
  | nil => simp [heads] at hm
  | cons r rs ih =>
    cases r with
    | nil =>
      simp only [heads, List.filterMap_cons, List.head?_nil] at hm
      simpa [popMax] using ih hm
    | cons x r =>
      by_cases hx : x = m
      · subst hx; simp [popMax]
      · simp only [heads, List.filterMap_cons, List.head?_cons, List.mem_cons] at hm
        rcases hm with hm | hm
        · exact absurd hm.symm hx
        · simp only [popMax, hx, ite_false, List.flatten_cons, List.cons_append]
          exact (((List.perm_append_left_iff r).2 (ih hm)).cons x).trans
            ((List.perm_middle.cons x).trans (List.Perm.swap m x _))

theorem le_head_of_mem {rs : List (List Nat)} (hr : Runs rs) {y : Nat} (hy : y ∈ rs.flatten) :
    ∃ h ∈ heads rs, y ≤ h := by
  obtain ⟨r, hrs, hyr⟩ := List.mem_flatten.1 hy
  cases r with
  | nil => simp at hyr
  | cons x t =>
    refine ⟨x, List.mem_filterMap.2 ⟨x :: t, hrs, rfl⟩, ?_⟩
    rcases List.mem_cons.1 hyr with rfl | hyt
    · exact le_rfl
    · exact List.rel_of_pairwise_cons (hr _ hrs) hyt

/-- The largest head is the newest fact of all. -/
theorem le_max {rs : List (List Nat)} (hr : Runs rs) {m : Nat} (hm : (heads rs).max? = some m) {y : Nat}
    (hy : y ∈ rs.flatten) : y ≤ m := by
  obtain ⟨h, hh, hyh⟩ := le_head_of_mem hr hy
  exact hyh.trans ((List.max?_eq_some_iff.1 hm).2 h hh)

theorem flatten_nil_of_heads {rs : List (List Nat)} (h : heads rs = []) : rs.flatten = [] := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | nil => simpa [heads] using ih (by simpa [heads] using h)
    | cons x t => simp [heads] at h

theorem popMax_runs {rs : List (List Nat)} (hr : Runs rs) (m : Nat) : Runs (popMax rs m) := by
  induction rs with
  | nil => intro r h; simp [popMax] at h
  | cons r rs ih =>
    have ih' := ih fun r' h' => hr r' (List.mem_cons_of_mem _ h')
    cases r with
    | nil =>
      intro r' h'
      simp only [popMax, List.mem_cons] at h'
      rcases h' with rfl | h'
      · exact .nil
      · exact ih' r' h'
    | cons x t =>
      intro r' h'
      simp only [popMax] at h'
      split at h'
      · rcases List.mem_cons.1 h' with rfl | h'
        · exact (List.pairwise_cons.1 (hr _ List.mem_cons_self)).2
        · exact hr r' (List.mem_cons_of_mem _ h')
      · rcases List.mem_cons.1 h' with rfl | h'
        · exact hr _ List.mem_cons_self
        · exact ih' r' h'

/-- The merge gives the newest facts: newest first, and every fact it leaves is older than every fact it gives. -/
theorem merge_top (n : Nat) {rs : List (List Nat)} (hr : Runs rs) :
    (merge n rs).ret.Pairwise (· ≥ ·) ∧
      ∃ rest, rs.flatten.Perm ((merge n rs).ret ++ rest) ∧ ∀ y ∈ rest, ∀ x ∈ (merge n rs).ret, y ≤ x := by
  induction n generalizing rs with
  | zero => exact ⟨.nil, rs.flatten, by simp [merge], by simp [merge]⟩
  | succ n ih =>
    simp only [merge]
    split
    · rename_i hnone
      refine ⟨.nil, [], ?_, by simp⟩
      rw [flatten_nil_of_heads (List.max?_eq_none_iff.1 hnone)]; simp
    · rename_i m hm
      obtain ⟨hp, rest, hperm, hrest⟩ := ih (popMax_runs hr m)
      have hmem : m ∈ heads rs := (List.max?_eq_some_iff.1 hm).1
      have hall := popMax_perm hmem
      have hle : ∀ y ∈ (popMax rs m).flatten, y ≤ m := fun y hy =>
        le_max hr hm (hall.symm.subset (List.mem_cons_of_mem _ hy))
      refine ⟨List.Pairwise.cons (fun x hx => hle x (hperm.symm.subset (List.mem_append_left _ hx))) hp,
        rest, by simpa using hall.trans (hperm.cons m), ?_⟩
      intro y hy x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hle y (hperm.symm.subset (List.mem_append_right _ hy))
      · exact hrest y hy x hx

/-- The merge fills the page: `n` facts, or all there are if fewer. -/
theorem merge_length_eq (n : Nat) (rs : List (List Nat)) :
    (merge n rs).ret.length = min n rs.flatten.length := by
  induction n generalizing rs with
  | zero => simp [merge]
  | succ n ih =>
    simp only [merge]
    split
    · rename_i hnone
      rw [flatten_nil_of_heads (List.max?_eq_none_iff.1 hnone)]; simp
    · rename_i m hm
      have hl := (popMax_perm (List.max?_eq_some_iff.1 hm).1).length_eq
      simp only [List.length_cons] at hl ⊢
      rw [ih, hl]; omega

/-- `highestIn` gives the newest n facts of the (distinct) keys: as many as there are up to n, newest first, and
every fact it leaves is older than every fact it gives. -/
theorem highestIn_top {K : Type} [DecidableEq K] (idx : K → List Nat) (keys : List K) (n : Nat)
    (hr : ∀ k ∈ keys, (idx k).Pairwise (· ≥ ·)) :
    (highestIn idx keys n).ret.length = min n (keys.dedup.map idx).flatten.length ∧
    (highestIn idx keys n).ret.Pairwise (· ≥ ·) ∧
      ∃ rest, (keys.dedup.map idx).flatten.Perm ((highestIn idx keys n).ret ++ rest) ∧
        ∀ y ∈ rest, ∀ x ∈ (highestIn idx keys n).ret, y ≤ x :=
  ⟨merge_length_eq n _, merge_top n (rs := keys.dedup.map idx) fun r h => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h; exact hr k (List.mem_dedup.1 hk)⟩

/-! ## Walking the attribute and filtering -/

/-- Walk the whole attribute, newest first, keeping what `keep` keeps, up to `n`: one step per fact looked at. -/
def walk (keep : Nat → Bool) : Nat → List Nat → TimeM ℕ (List Nat)
  | 0, _ => ⟨[], 0⟩
  | _, [] => ⟨[], 0⟩
  | n + 1, x :: xs =>
    if keep x then let r := walk keep n xs; ⟨x :: r.ret, r.time + 1⟩
    else let r := walk keep (n + 1) xs; ⟨r.ret, r.time + 1⟩

/-- Facts of other keys newer than the keys' newest are each looked at: with quiet keys, that is the whole
attribute, however few facts the answer has. -/
theorem walk_quiet (keep : Nat → Bool) (n : Nat) (pre rest : List Nat) (hpre : ∀ x ∈ pre, keep x = false) :
    pre.length ≤ (walk keep (n + 1) (pre ++ rest)).time := by
  induction pre with
  | nil => simp
  | cons x pre ih =>
    simp only [List.cons_append, walk, hpre x List.mem_cons_self, List.length_cons]
    exact Nat.succ_le_succ (ih fun y hy => hpre y (List.mem_cons_of_mem _ hy))

end Lib.Cost
