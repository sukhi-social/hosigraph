-- Copyright 2022-2023 VMware, Inc.
-- SPDX-License-Identifier: BSD-2-Clause
-- Ported from Lean 3 (src/stream_elim.lean) to Lean 4.  `∫ s` is written `stream_elim s`.  The Lean 3
-- `example` showing that `stream_elim` has no incremental version was a `sorry` sketch and is left out.
import DBSP.Incremental
import Mathlib.Tactic.Abel

/-!
# Stream introduction and elimination

`δ0 x` is the stream that is `x` at time 0 and `0` afterwards.  `stream_elim s` sums a stream that is
eventually zero.  Together they let a nested (recursive) computation run inside one outer time step.
-/

namespace DBSP

section zero

variable {a : Type} [Zero a]

/-- The stream holding `x` at time 0 and `0` afterwards. -/
def δ0 (x : a) : Stream a := fun t => if t = 0 then x else 0

@[simp] theorem δ0_apply (x : a) (n : ℕ) : δ0 x n = if n = 0 then x else 0 := rfl

@[simp] theorem δ0_0 : δ0 (0 : a) = 0 := by
  funext n; simp [δ0]

/-- The stream is zero from time `n` on. -/
def zero_after (s : Stream a) (n : ℕ) : Prop := ∀ t ≥ n, s t = 0

theorem zero_after_ge {s : Stream a} {n1 : ℕ} (pf1 : zero_after s n1) : ∀ n2 ≥ n1, zero_after s n2 :=
  fun _ hge m hge2 => pf1 m (by omega)

theorem δ0_zero_after (x : a) : zero_after (δ0 x) 1 := by
  intro t hge
  simp only [δ0_apply]
  rw [if_neg (by omega)]

end zero

variable {a : Type} [AddCommGroup a]

/-- Drop the first `k` values. -/
def drop (k : ℕ) (s : Stream a) : Stream a := fun n => s (k + n)

theorem sum_vals_split (s : Stream a) (n k : ℕ) :
    sum_vals s (n + k) = sum_vals s n + sum_vals (drop n s) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, sum_vals_succ, ih, sum_vals_succ]
    simp only [drop]
    abel

theorem sum_vals_zero_ge (s : Stream a) (n m : ℕ) (hz : zero_after s n) (hge : m ≥ n) :
    sum_vals s n = sum_vals s m := by
  have h := sum_vals_split s n (m - n)
  have hdiff : m = n + (m - n) := by omega
  rw [hdiff, h, sum_vals_zero (drop _ _) (fun t => hz _ (by omega)), add_zero]

theorem sum_vals_eq (s : Stream a) (n1 n2 : ℕ) (hz1 : zero_after s n1) (hz2 : zero_after s n2) :
    sum_vals s n1 = sum_vals s n2 := by
  rcases le_total n1 n2 with h | h
  · exact sum_vals_zero_ge s n1 n2 hz1 h
  · exact (sum_vals_zero_ge s n2 n1 hz2 h).symm

open Classical in
/-- Sum an eventually-zero stream (`0` if the stream never settles). -/
noncomputable def stream_elim (s : Stream a) : a :=
  if h : ∃ n, zero_after s n then sum_vals s h.choose else 0

theorem stream_elim_zero_after (s : Stream a) (n : ℕ) (pf : zero_after s n) :
    stream_elim s = sum_vals s n := by
  have h : ∃ n, zero_after s n := ⟨n, pf⟩
  unfold stream_elim
  rw [dif_pos h]
  exact sum_vals_eq s _ _ h.choose_spec pf

@[simp] theorem stream_elim_0 : stream_elim (0 : Stream a) = 0 := by
  rw [stream_elim_zero_after (0 : Stream a) 0 (fun _ _ => rfl)]; rfl

theorem stream_elim_delta (x : a) : stream_elim (δ0 x) = x := by
  rw [stream_elim_zero_after _ 1 (δ0_zero_after x)]
  simp

theorem delta_linear : ∀ (x y : a), δ0 (x + y) = δ0 x + δ0 y := by
  intro x y
  funext t
  simp only [δ0_apply, stream_add_apply]
  split_ifs <;> simp

@[simp] theorem delta_incremental : incremental (lifting (@δ0 a _)) = lifting δ0 :=
  lti_incremental _ (lifting_lti _ delta_linear)

theorem sum_vals_linear (s1 s2 : Stream a) (n : ℕ) :
    sum_vals (s1 + s2) n = sum_vals s1 n + sum_vals s2 n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_vals_succ, ih, stream_add_apply, sum_vals_succ, sum_vals_succ]; abel

theorem sum_zero_after {s1 s2 : Stream a} {n1 : ℕ} (pf1 : zero_after s1 n1) {n2 : ℕ}
    (pf2 : zero_after s2 n2) : zero_after (s1 + s2) (max n1 n2) := by
  intro m hge
  rw [stream_add_apply, pf1 m (by omega), pf2 m (by omega), add_zero]

theorem sub_zero_after {s1 s2 : Stream a} {n1 : ℕ} (pf1 : zero_after s1 n1) {n2 : ℕ}
    (pf2 : zero_after s2 n2) : zero_after (s1 - s2) (max n1 n2) := by
  intro m hge
  rw [stream_sub_apply, pf1 m (by omega), pf2 m (by omega), sub_zero]

theorem stream_elim_linear (s1 s2 : Stream a) (n1 : ℕ) (pf1 : zero_after s1 n1) (n2 : ℕ)
    (pf2 : zero_after s2 n2) : stream_elim (s1 + s2) = stream_elim s1 + stream_elim s2 := by
  rw [stream_elim_zero_after s1 _ pf1, stream_elim_zero_after s2 _ pf2,
    stream_elim_zero_after _ _ (sum_zero_after pf1 pf2),
    sum_vals_zero_ge s1 _ (max n1 n2) pf1 (le_max_left _ _),
    sum_vals_zero_ge s2 _ (max n1 n2) pf2 (le_max_right _ _)]
  exact sum_vals_linear _ _ _

theorem stream_elim_time_invariant : time_invariant (lifting (@stream_elim a _)) :=
  lifting_time_invariant _ stream_elim_0

theorem integral_zero (s : Stream a) (n : ℕ) : zero_after (I s) n → zero_after s n.succ := by
  intro hz m hge
  have hm := hz m (by omega)
  rw [integral_unfold, stream_add_apply, delay_sub_1 _ _ (by omega), hz (m - 1) (by omega), add_zero] at hm
  exact hm

theorem integral_nested_unfold (s : Stream (Stream a)) (t : ℕ) : 0 < t → I s t = s t + I s (t - 1) := by
  intro hnz
  conv_lhs => rw [integral_unfold]
  rw [stream_add_apply, delay_sub_1 _ _ hnz]

theorem integral_zero' (s : Stream (Stream a)) (t n : ℕ) :
    zero_after (I s t) n → zero_after (I s (t - 1)) n → zero_after (s t) n.succ := by
  intro hz hz'
  by_cases ht : t = 0
  · subst ht
    rw [integral_0] at hz
    exact zero_after_ge hz _ (by omega)
  · intro m hge
    have h := integral_nested_unfold s t (by omega)
    have e := congrFun h m
    rw [stream_add_apply, hz m (by omega), hz' m (by omega), add_zero] at e
    exact e.symm

theorem integral_delta (x : a) : I (δ0 x) = fun _ => x := by
  funext t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [integral_unfold, stream_add_apply, delay_succ, ih]
    simp

@[simp] theorem integral_delta_apply (x : a) (n : ℕ) : I (δ0 x) n = x := by
  rw [integral_delta]

variable {b : Type} [AddCommGroup b]

theorem nested_zpp (Q : operator a b) : time_invariant Q → stream_elim (Q (δ0 0)) = 0 := by
  intro hti
  rw [δ0_0, time_invariant_zpp _ hti, stream_elim_0]

end DBSP
