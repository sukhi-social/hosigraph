-- Copyright 2022-2023 VMware, Inc.
-- SPDX-License-Identifier: BSD-2-Clause
-- Ported from Lean 3 (src/recursive.lean) to Lean 4.
import DBSP.RelationalIncremental
import DBSP.StreamElim
import Mathlib.Logic.Function.Iterate

/-!
# Recursive queries

A recursive query `R` is computed by iterating it from `0` inside a nested stream and eliminating the
nested stream.  When the iteration reaches a fixpoint, the circuit returns it (`recursive_fixpoint_ok`).
The semi-naive evaluation, which feeds only changes around the loop, computes the same result
(`seminaive_equiv`).
-/

namespace DBSP

open ZSet

section recursion

variable {a : Type} [DecidableEq a] (R : Z[a] → Z[a])

/-- The successive approximations `R 0, R (R 0), ...`. -/
def approxs : Stream Z[a] := fix (fun o => lifting R (delay o))

theorem approxs_unfold : approxs R = lifting R (delay (approxs R)) :=
  fix_eq _ (causal_strict_strict _ delay_strict _ (lifting_causal R))

noncomputable def recursive_fixpoint : Z[a] := stream_elim (D (approxs R))

theorem approxs_apply (n : ℕ) : approxs R n = R^[n.succ] 0 := by
  induction n with
  | zero => rw [approxs_unfold, lifting_eq, delay_t_0]; rfl
  | succ n ih =>
    rw [approxs_unfold, lifting_eq, delay_succ, ih]
    exact (Function.iterate_succ_apply' R _ 0).symm

theorem approxs_unfold_succ (n : ℕ) : approxs R n.succ = R (approxs R n) := by
  rw [approxs_apply, approxs_apply, Function.iterate_succ_apply']

theorem eq_succ_is_fixpoint (n : ℕ) (heqn : R^[n.succ] 0 = R^[n] 0) : ∀ m ≥ n, R^[m] 0 = R^[n] 0 := by
  intro m hge
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
  clear hge
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, ← Function.iterate_succ_apply' R n 0, heqn]

theorem derivative_approx_almost_zero (n : ℕ) (heqn : R^[n.succ] 0 = R^[n] 0) :
    zero_after (D (approxs R)) n.succ := by
  intro m hge
  rw [derivative_difference_t _ _ (by omega), approxs_apply, approxs_apply,
    eq_succ_is_fixpoint R n heqn m.succ (by omega), eq_succ_is_fixpoint R n heqn (m - 1).succ (by omega),
    sub_self]

theorem recursive_fixpoint_ok (n : ℕ) (heqn : R^[n.succ] 0 = R^[n] 0) : recursive_fixpoint R = R^[n] 0 := by
  unfold recursive_fixpoint
  rw [stream_elim_zero_after _ n.succ (derivative_approx_almost_zero R n heqn), ← integral_sum_vals,
    derivative_integral, approxs_apply, heqn]

end recursion

section seminaive

variable {a b : Type} [DecidableEq a] [DecidableEq b] (R : Z[b] → Z[a] → Z[a])

/-- Naive evaluation: rerun the whole query on the integrated input at every step. -/
noncomputable def naive : Z[b] → Z[a] :=
  fun i => stream_elim (D (fix (fun o => lifting2 R (I (δ0 i)) (delay o))))

/-- Semi-naive evaluation: feed only changes around the loop. -/
noncomputable def seminaive : Z[b] → Z[a] :=
  fun i => stream_elim (fix (fun o => incremental2 (lifting2 R) (δ0 i) (delay o)))

theorem seminaive_equiv : seminaive R = naive R := by
  funext x
  unfold naive seminaive
  have h := congrFun (cycle_incremental (lifting2 R) (by rw [uncurry_op_lifting2]; exact lifting_causal _))
    (δ0 x)
  rw [incremental_unfold] at h
  rw [← h]

theorem naive_ok (i : Z[b]) (n : ℕ) (heqn : (R i)^[n.succ] 0 = (R i)^[n] 0) : naive R i = (R i)^[n] 0 := by
  rw [← recursive_fixpoint_ok (R i) n heqn]
  have hbody : (fun o => lifting2 R (I (δ0 i)) (delay o)) = (fun o => lifting (R i) (delay o)) := by
    funext o t
    simp
  simp only [naive, recursive_fixpoint, approxs, hbody]

theorem seminaive_ok (i : Z[b]) (n : ℕ) (heqn : (R i)^[n.succ] 0 = (R i)^[n] 0) :
    seminaive R i = (R i)^[n] 0 := by
  rw [seminaive_equiv]
  exact naive_ok R i n heqn

end seminaive

end DBSP
