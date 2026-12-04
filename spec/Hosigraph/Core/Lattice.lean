/-
# Idempotent views: absorbing twice is absorbing once

A commutative view whose monoid is also idempotent (`a * a = a`) is a join-semilattice (Mathlib's
`SemilatticeSup`, with `*` as `⊔`): its value only grows, and an event already in it changes nothing.  So

* what matters is *which* events were absorbed, not how often nor in what order (`run_eq_of_mem_iff`);
* a rebuild may use chunks that overlap, as long as together they hold every event (`Store.Merge.cover`);
* catching up may start anywhere at or before `folded` (`Kept.catchUpFrom_inv`): absorbing again what the store
  already has is harmless.  `folded` then is only where it is cheapest to start, not a number the store's truth
  depends on: a store that lost track of it can catch up from 0.
-/
import Hosigraph.Core.Kept
import Mathlib.Order.Lattice

namespace Core

variable {E : Type}

namespace Summary

/-- The view's monoid is idempotent. -/
def Idem (S : Summary E) : Prop := ∀ a : S.M, a * a = a

/-- A commutative, idempotent view is a join-semilattice, with `*` as `⊔`. -/
abbrev semilattice (S : Summary E) (comm : S.Comm) (idem : S.Idem) : SemilatticeSup S.M :=
  @SemilatticeSup.mk' S.M ⟨(· * ·)⟩ comm (fun a b c => mul_assoc a b c) idem

/-- An event already in the view changes nothing. -/
theorem run_mul_of_mem (S : Summary E) (comm : S.Comm) (idem : S.Idem) {xs : List E} {y : E} (hy : y ∈ xs) :
    S.run xs * S.of y = S.run xs := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hy
  rw [S.run_perm comm List.perm_middle, S.run_cons, mul_assoc, comm (S.run _) (S.of y), ← mul_assoc, idem]

/-- Events already in the view change nothing. -/
theorem run_mul_of_subset (S : Summary E) (comm : S.Comm) (idem : S.Idem) {xs ys : List E}
    (h : ∀ y ∈ ys, y ∈ xs) : S.run xs * S.run ys = S.run xs := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [S.run_cons, ← mul_assoc, S.run_mul_of_mem comm idem (h y (by simp)), ih fun z hz => h z (by simp [hz])]

/-- Only which events, not how often nor in what order. -/
theorem run_eq_of_mem_iff (S : Summary E) (comm : S.Comm) (idem : S.Idem) {xs ys : List E}
    (h : ∀ x, x ∈ xs ↔ x ∈ ys) : S.run xs = S.run ys := by
  rw [← S.run_mul_of_subset comm idem (xs := xs) (ys := ys) (fun y hy => (h y).2 hy), comm,
    S.run_mul_of_subset comm idem (fun y hy => (h y).1 hy)]

/-- The view only grows: more events, a larger value, in the semilattice's order. -/
theorem run_mono (S : Summary E) (comm : S.Comm) (idem : S.Idem) {xs ys : List E} (h : ∀ x ∈ xs, x ∈ ys) :
    (S.semilattice comm idem).le (S.run xs) (S.run ys) := by
  show S.run xs * S.run ys = S.run ys
  rw [comm]; exact S.run_mul_of_subset comm idem h

end Summary

variable {S : Summary E}

/-- Chunks that may overlap, merged: the summary of the events, when together they hold every event. -/
theorem Store.Merge.cover {V : Store S} (m : Store.Merge V) (comm : S.Comm) (idem : S.Idem) {es : List E}
    (chunks : List (List E)) (h : ∀ x, x ∈ es ↔ x ∈ chunks.flatten) :
    V.read ((chunks.map V.build).foldr m.merge V.empty) = S.run es := by
  rw [S.run_eq_of_mem_iff comm idem h, S.run_flatten]
  clear h
  induction chunks with
  | nil => exact V.read_empty
  | cons c cs ih => rw [List.map_cons, List.foldr_cons, m.read_merge, ih, V.read_build]; rfl

namespace Kept
variable {V : Store S}

/-- Catching up from `j`, which may be before `folded`: what is between is absorbed again. -/
def catchUpFrom (k : Kept V) (j : Nat) : Kept V := ⟨k.log, V.absorbAll k.st (k.log.drop j), k.log.length⟩

theorem catchUpFrom_inv (comm : S.Comm) (idem : S.Idem) {k : Kept V} (hi : k.Inv) {j : Nat}
    (hj : j ≤ k.folded) : (k.catchUpFrom j).Inv ∧ (k.catchUpFrom j).CaughtUp := by
  refine ⟨⟨le_rfl, ?_⟩, rfl⟩
  obtain ⟨hf, hr⟩ := hi
  have hsplit : k.log.drop j = (k.log.take k.folded).drop j ++ k.log.drop k.folded := by
    conv_lhs => rw [← List.take_append_drop k.folded k.log]
    rw [List.drop_append_of_le_length (by rw [List.length_take]; omega)]
  show V.read (V.absorbAll k.st (k.log.drop j)) = S.run (k.log.take k.log.length)
  rw [V.read_absorbAll, hr, hsplit, S.run_append, ← mul_assoc,
    S.run_mul_of_subset comm idem (fun y hy => List.mem_of_mem_drop hy), ← S.run_append,
    List.take_append_drop, List.take_length]

/-- So a store that lost track of `folded` catches up from the start. -/
theorem catchUpFrom_zero (comm : S.Comm) (idem : S.Idem) {k : Kept V} (hi : k.Inv) :
    V.read (k.catchUpFrom 0).st = S.run k.log := by
  have h := (catchUpFrom_inv comm idem hi (Nat.zero_le _)).1.2
  simpa [catchUpFrom] using h

end Kept
end Core
