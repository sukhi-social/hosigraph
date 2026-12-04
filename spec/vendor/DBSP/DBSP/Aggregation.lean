-- Copyright 2022-2023 VMware, Inc.
-- SPDX-License-Identifier: BSD-2-Clause
-- Ported from Lean 3 (src/aggregation.lean) to Lean 4.
import DBSP.Relational
import Mathlib.Data.Rat.Init
import Mathlib.Algebra.Order.Field.Rat

/-!
# Aggregation

`count` and `sum` as linear functions on Z-sets, and their singleton-producing versions.
-/

namespace DBSP

open ZSet

section count

variable {a : Type} [DecidableEq a]

/-- The number of rows, counting multiplicities. -/
def count (m : Z[a]) : ℤ := m.support.sum (fun x => m x)

def count' : Z[a] → Z[ℤ] := fun m => {count m}

theorem count_ok (s : Finset a) : count (ZSet.from_set s) = s.card := by
  unfold count
  rw [from_set_support, Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp [hx]

theorem count_linear (m1 m2 : Z[a]) : count (m1 + m2) = count m1 + count m2 :=
  general_sum_linear (fun _ m => m) m1 m2 (fun _ => rfl) (fun _ _ _ => rfl)

theorem count'_ok (s : Finset a) : ZSet.to_set (count' (ZSet.from_set s)) = {(s.card : ℤ)} := by
  unfold count' ZSet.to_set
  rw [count_ok, support_single]

end count

namespace ZSet

/-- The sum of the rows, weighted by multiplicity. -/
protected def sum (m : Z[ℚ]) : ℚ := m.support.sum (fun x => x * m x)

def sum' : Z[ℚ] → Z[ℚ] := fun m => {ZSet.sum m}

theorem sum_ok (s : Finset ℚ) : ZSet.sum (ZSet.from_set s) = s.sum (fun x => x) := by
  unfold ZSet.sum
  rw [from_set_support]
  apply Finset.sum_congr rfl
  intro x hx
  simp [hx]

theorem sum_linear (m1 m2 : Z[ℚ]) : ZSet.sum (m1 + m2) = ZSet.sum m1 + ZSet.sum m2 :=
  general_sum_linear (fun x (m : ℤ) => x * (m : ℚ)) m1 m2 (fun _ => by simp)
    (fun _ _ _ => by push_cast; ring)

theorem sum'_ok (s : Finset ℚ) : ZSet.to_set (sum' (ZSet.from_set s)) = {s.sum (fun x => x)} := by
  unfold sum' ZSet.to_set
  rw [sum_ok, support_single]

end ZSet

end DBSP
