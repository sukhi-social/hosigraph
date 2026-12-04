/-
# Merging two worlds

Two worlds that share a past and then went apart (a fork, a replica that wrote on its own, a backup restored and
written to) each keep a khana.  Since the khana is a join-semilattice (Impl.Lattice), merging them is `*`: it is
commutative, associative and idempotent (`merge_comm`, `merge_assoc`, `merge_self`), and the shared past counts
once (`merge_eq_run`: the merge is the khana of the records of either world, each once).

What the merge *means* needs the seqs to be unique across the worlds (`merge_meaning`): when the records of both
can be put in one order of increasing seq (two worlds with the same seq for different records cannot), the merged
khana says what Spec's fold of the events in that order says.  In practice: a seq with the world's name in it, or
seqs given out from one counter.  Without that the merge means no order at all (`collide_both`): two worlds that
each set a one-valued attribute, with the same seq, merge into a khana where both values hold, which no order of
the two events gives (`collide_no_order`).
-/
import Hosigraph.Impl.Lattice

namespace Impl
open Spec Core

theorem lwwS_idem : lwwS.Idem := Lww.mul_self

theorem merge_comm (x y : Lww) : x * y = y * x := mul_comm x y
theorem merge_assoc (x y z : Lww) : x * y * z = x * (y * z) := mul_assoc x y z
theorem merge_self (x : Lww) : x * x = x := Lww.mul_self x

/-- The merge of two worlds' khanas is the khana of the records of either, each counted once, in any order. -/
theorem merge_eq_run (xs ys zs : List (Nat × Op)) (hz : ∀ r, r ∈ xs ∨ r ∈ ys ↔ r ∈ zs) :
    lwwS.run xs * lwwS.run ys = lwwS.run zs := by
  rw [← lwwS.run_append]
  exact lwwS.run_eq_of_mem_iff lwwS_comm lwwS_idem fun r => by simp [hz]

/-- With seqs unique across the worlds, the merge says what Spec's fold of the events, in seq order, says. -/
theorem merge_meaning (s : Schema) (xs ys zs : List (Nat × Op)) (B : Nat) (hz : ∀ r, r ∈ xs ∨ r ∈ ys ↔ r ∈ zs)
    (hs : Seqs zs B) (hB : 1 ≤ B) (e : EId) (a : Attr) (v : Val) :
    holds s (lwwS.run xs * lwwS.run ys) e a v ↔ fold s (zs.map Prod.snd) e a v = true := by
  rw [merge_eq_run xs ys zs hz]; exact (lww_correct s zs B hs hB).2 e a v

/-! ## The same seq in both worlds -/

def oneValued : Schema := ⟨fun _ => .one⟩

/-- Two worlds each set attribute 0 of entity 0, with the same seq: one to 1, one to 2. -/
def worldA : List (Nat × Op) := [(1, .create 0 0 1)]
def worldB : List (Nat × Op) := [(1, .create 0 0 2)]

theorem collide_cell (w : Val) :
    (lwwS.run worldA * lwwS.run worldB) 0 0 w = if w = 1 ∨ w = 2 then (3, 1) else (0, 0) := by
  have hA : lwwS.run worldA = cellOf (1, .create 0 0 1) := by
    rw [worldA, Summary.run_cons]; exact mul_one _
  have hB : lwwS.run worldB = cellOf (1, .create 0 0 2) := by
    rw [worldB, Summary.run_cons]; exact mul_one _
  rw [hA, hB, Lww.mul_apply]
  simp only [cellOf]
  by_cases h1 : w = 1 <;> by_cases h2 : w = 2 <;> simp_all

/-- Merged, both values hold. -/
theorem collide_both :
    holds oneValued (lwwS.run worldA * lwwS.run worldB) 0 0 1 ∧
      holds oneValued (lwwS.run worldA * lwwS.run worldB) 0 0 2 := by
  refine ⟨⟨?_, fun _ w => ?_⟩, ⟨?_, fun _ w => ?_⟩⟩
  all_goals (erw [collide_cell]; try erw [collide_cell])
  all_goals split_ifs <;> simp_all

/-- No order of the two events gives both. -/
theorem collide_no_order (ops : List Op)
    (hp : ops = [.create 0 0 1, .create 0 0 2] ∨ ops = [.create 0 0 2, .create 0 0 1]) :
    ¬ (fold oneValued ops 0 0 1 = true ∧ fold oneValued ops 0 0 2 = true) := by
  rcases hp with rfl | rfl <;> decide

end Impl
