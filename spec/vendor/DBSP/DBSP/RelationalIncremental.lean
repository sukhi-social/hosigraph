-- Copyright 2022-2023 VMware, Inc.
-- SPDX-License-Identifier: BSD-2-Clause
-- Ported from Lean 3 (src/relational_incremental.lean) to Lean 4.
import DBSP.Relational
import DBSP.Incremental

/-!
# Incremental relational operators

Linear operators (`flatmap`, `map`, `filter`) are their own incremental versions, the equi-join is
bilinear, and `distinct` has the cheap incremental form `distinct_incremental`, which looks only at the
elements touched by the current change.
-/

namespace DBSP

open ZSet

variable {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- The change in `distinct` at one element, given the integrated input `i` and the change `d`. -/
def distinct_H_at (i d : Z[A]) : A → ℤ := fun x =>
  if 0 < i x ∧ (i + d) x ≤ 0 then -1 else if i x ≤ 0 ∧ 0 < (i + d) x then 1 else 0

def distinct_H (i d : Z[A]) : Z[A] := DFinsupp.mk (i.support ∪ d.support) (fun x => distinct_H_at i d x)

@[simp] theorem distinct_H_apply (i d : Z[A]) (x : A) : distinct_H i d x = distinct_H_at i d x := by
  simp only [distinct_H, DFinsupp.mk_apply, Finset.mem_union, DFinsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · push Not at h
    simp [distinct_H_at, h.1, h.2]

/-- `distinct` on a stream of changes, computed from the previous integral and the current change. -/
def distinct_incremental : Stream Z[A] → Stream Z[A] := fun d => lifting2 distinct_H (delay (I d)) d

theorem distinct_H_correct (i d : Z[A]) (a : A) : distinct (i + d) a - distinct i a = distinct_H_at i d a := by
  simp only [distinct_apply, distinct_H_at, ZSet.add_apply]
  split_ifs <;> omega

theorem distinct_incremental_ok : incremental (lifting (@distinct A _)) = @distinct_incremental A _ := by
  funext d t
  rw [incremental_unfold]
  ext a
  simp only [distinct_incremental, lifting2_apply, distinct_H_apply]
  rcases t with _ | n
  · rw [derivative_0, lifting_eq, integral_0, delay_t_0, ← distinct_H_correct, zero_add, distinct_0]
    simp
  · have hI : I d (n + 1) = I d n + d (n + 1) := by
      conv_lhs => rw [integral_unfold d]
      rw [stream_add_apply, delay_succ, add_comm]
    rw [derivative_difference_t _ _ (Nat.succ_pos n), Nat.succ_sub_one, ZSet.sub_apply, lifting_eq,
      lifting_eq, Nat.succ_eq_add_one, hI, delay_succ, distinct_H_correct]

@[simp] theorem flatmap_incremental (f : A → Z[B]) :
    incremental (lifting (ZSet.flatmap f)) = lifting (ZSet.flatmap f) :=
  lti_incremental _ (lifting_lti _ (flatmap_linear f))

@[simp] theorem map_incremental (f : A → B) : incremental (lifting (ZSet.map f)) = lifting (ZSet.map f) :=
  flatmap_incremental _

@[simp] theorem lifting_map_incremental (f : A → B) :
    incremental (lifting (lifting (ZSet.map f))) = lifting (lifting (ZSet.map f)) :=
  lti_incremental _ (lifting_lti _ (lifting_linear _ (map_linear f)))

@[simp] theorem map_incremental_unfolded (f : A → B) (s : Stream Z[A]) :
    D (lifting (ZSet.map f) (I s)) = lifting (ZSet.map f) s := by
  rw [← incremental_unfold, map_incremental]

theorem equi_join_incremental (π1 : A → C) (π2 : B → C) :
    incremental2 (lifting2 (equi_join π1 π2)) = times_incremental (lifting2 (equi_join π1 π2)) :=
  bilinear_incremental _ ((lifting2_time_invariant _).mpr (equi_join_0_l π1 π2 0))
    (lifting_bilinear _ (equi_join_bilinear π1 π2))

@[simp] theorem filter_incremental (p : A → Prop) [DecidablePred p] :
    incremental (lifting (filter p)) = lifting (filter p) :=
  lti_incremental _ (lifting_lti _ (filter_linear p))

end DBSP
