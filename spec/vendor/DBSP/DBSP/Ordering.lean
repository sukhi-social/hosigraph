-- Copyright 2022-2023 VMware, Inc.
-- SPDX-License-Identifier: BSD-2-Clause
-- Ported from Lean 3 (src/ordering.lean) to Lean 4.  `ordered_add_comm_group` is Mathlib's unbundled
-- `AddCommGroup` + `PartialOrder` + `IsOrderedAddMonoid`.
import DBSP.Linear
import Mathlib.Algebra.Order.Group.Defs

/-!
# Positive and monotone streams

The integral of a positive stream is monotone, and the derivative of a monotone stream that starts
non-negative is positive.  The extra hypothesis `0 ≤ s 0` is needed: without it the claim fails whenever
the group has a negative element.
-/

namespace DBSP

variable {a : Type} [AddCommGroup a] [PartialOrder a] [IsOrderedAddMonoid a]

def positive (s : Stream a) : Prop := 0 ≤ s

def stream_monotone (s : Stream a) : Prop := ∀ t, s t ≤ s (t + 1)

def is_positive {b : Type} [AddCommGroup b] [PartialOrder b] (f : Stream a → Stream b) : Prop :=
  ∀ s, positive s → 0 ≤ f s

theorem stream_monotone_order (s : Stream a) : stream_monotone s ↔ (∀ t1 t2, t1 ≤ t2 → s t1 ≤ s t2) := by
  constructor
  · intro h t1 t2 hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact le_trans (ih (by omega)) (h _)
  · intro h t
    exact h _ _ (by omega)

theorem integral_monotone (s : Stream a) : positive s → stream_monotone (I s) := by
  intro hp t
  rw [integral_sum_vals, integral_sum_vals, sum_vals_succ]
  have h : 0 ≤ s (t + 1) := hp (t + 1)
  exact le_add_of_nonneg_left h

theorem derivative_pos (s : Stream a) : 0 ≤ s 0 → stream_monotone s → positive (D s) := by
  intro h0 hp t
  show 0 ≤ D s t
  rcases t with _ | t
  · rw [derivative_0]; exact h0
  · rw [derivative_difference_t _ _ (Nat.succ_pos t), Nat.succ_sub_one]
    exact sub_nonneg.mpr (hp t)

theorem derivative_pos_counter_example :
    (∃ (x : a), x < 0) → ¬(∀ (s : Stream a), stream_monotone s → positive (D s)) := by
  rintro ⟨x, hneg⟩ h
  have hpos := h (fun _ => x) (fun _ => le_rfl) 0
  have : (0 : a) ≤ x := by
    have e : D (fun _ => x) 0 = x := derivative_0 _
    exact e ▸ hpos
  exact absurd hneg (not_lt_of_ge this)

end DBSP
