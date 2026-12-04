/-
# hosigraph's views are semilattices

Each of the three tables is written by "take the larger" on one key, and so is idempotent: the khana (`Lww`: per
fact, the larger stamp and create seq; this is exactly the order Mathlib puts on `EId → Attr → Val → ℕ × ℕ`,
`Lww.mul_eq_sup`), the registry (`First`: per public id, the binding with the smaller seq), the erased ids
(`Ids`: union).  So `hosiS` is a join-semilattice (`hosiS_idem`), and from `Core.Lattice`:

* `recoverFrom`: recovering from any point at or before `folded` gives a ready hosi.  Absorbing a record twice is
  absorbing it once, so a recovery that is not sure what the store has can absorb from earlier, even from the
  start of the log;
* `rebuild_cover`: a rebuild may use chunks that overlap (a chunk retried, a region read twice), as long as
  together they hold every record.

These hold for a backend that is a `Store` of `hosiS`, that is, one that keeps the three tables as "take the
larger" (Impl.Khana's cells).  A store that overwrites a fact in place (Datalevin's datoms today) is not covered:
for it, re-absorbing would need an argument of its own.
-/
import Hosigraph.Impl.Hosi
import Hosigraph.Core.Lattice
import Mathlib.Order.Lattice
import Mathlib.Order.Basic

namespace Impl
open Spec Core Spec.Design

/-- The khana's join is the pointwise maximum: Mathlib's `⊔` on `EId → Attr → Val → ℕ × ℕ`. -/
theorem Lww.mul_eq_sup (x y : Lww) :
    (x * y : Lww) = ((x : EId → Attr → Val → ℕ × ℕ) ⊔ (y : EId → Attr → Val → ℕ × ℕ) : EId → Attr → Val → ℕ × ℕ) :=
  rfl

theorem Lww.mul_self (x : Lww) : x * x = x := by
  rw [Lww.mul_eq_sup]; exact @sup_idem (EId → Attr → Val → ℕ × ℕ) _ x

theorem Ids.mul_self (x : Ids) : x * x = x := funext fun e => Bool.or_self (x e)

theorem pick_self (x : Option (Nat × Nat)) : pick x x = x := by
  rcases x with _ | ⟨i, e⟩
  · rfl
  · simp [pick]

theorem First.mul_self (x : First) : x * x = x := funext fun p => pick_self (x p)

theorem hosiS_idem : hosiS.Idem := fun ⟨k, r, x⟩ =>
  Prod.ext (Lww.mul_self k) (Prod.ext (First.mul_self r) (Ids.mul_self x))

namespace Hosi
variable {V : Store hosiS}

/-- Recovery from `j`, at or before `folded`: what is between is absorbed again. -/
def recoverFrom (h : Hosi V) (j : Nat) : Hosi V := ⟨h.kept.catchUpFrom j, h.next⟩

theorem recoverFrom_ready {h : Hosi V} (hi : h.Inv) {j : Nat} (hj : j ≤ h.kept.folded) : (h.recoverFrom j).Ready :=
  have hc := Kept.catchUpFrom_inv hosiS_comm hosiS_idem hi.1 hj
  ⟨⟨hc.1, hi.2.1, hi.2.2⟩, hc.2⟩

/-- So recovery needs no `folded`: from the start of the log, the store is ready again. -/
theorem recover_from_start {h : Hosi V} (hi : h.Inv) : (h.recoverFrom 0).Ready :=
  recoverFrom_ready hi (Nat.zero_le _)

/-- A rebuild from chunks that may overlap, as long as together they hold every record. -/
theorem rebuild_cover {h : Hosi V} (hr : h.Ready) (m : Store.Merge V) (chunks : List (List Rec))
    (hc : ∀ r, r ∈ h.kept.log ↔ r ∈ chunks.flatten) :
    V.read ((chunks.map V.build).foldr m.merge V.empty) = V.read h.kept.st := by
  rw [m.cover hosiS_comm hosiS_idem chunks hc, read_ready hr]

end Hosi
end Impl
