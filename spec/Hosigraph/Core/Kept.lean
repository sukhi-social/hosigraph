/-
# A store kept beside the history

The writer keeps a history and, beside it, a store with how many events it has absorbed (`folded`).  One
invariant: the store reads the summary of the first `folded` events.  A write keeps it when the store is caught
up; a write whose absorption failed (or is not known) keeps it too; catching up absorbs the rest.  A reader takes
`folded` and the store, and reads the history up to `folded` later: it sees one moment (`snapshot_consistent`).
-/
import Hosigraph.Core.History
import Hosigraph.Core.Store

namespace Core

variable {E : Type} {S : Summary E}

structure Kept (V : Store S) where
  log : List E
  st : V.St
  folded : Nat

namespace Kept
variable {V : Store S}

def Inv (k : Kept V) : Prop := k.folded ≤ k.log.length ∧ V.read k.st = S.run (k.log.take k.folded)
def CaughtUp (k : Kept V) : Prop := k.folded = k.log.length

def init (V : Store S) : Kept V := ⟨[], V.empty, 0⟩
def write (k : Kept V) (e : E) : Kept V := ⟨k.log ++ [e], V.absorb k.st e, k.folded + 1⟩
def writeUncertain (k : Kept V) (e : E) : Kept V := { k with log := k.log ++ [e] }
def catchUp (k : Kept V) : Kept V := ⟨k.log, V.absorbAll k.st (k.log.drop k.folded), k.log.length⟩

theorem init_inv : (init V).Inv := ⟨le_rfl, V.read_empty⟩
theorem init_caughtUp : (init V).CaughtUp := rfl

theorem read_now {k : Kept V} (hi : k.Inv) (hc : k.CaughtUp) : V.read k.st = S.run k.log := by
  rw [hi.2, hc, List.take_length]

theorem write_inv {k : Kept V} (hi : k.Inv) (hc : k.CaughtUp) (e : E) : (k.write e).Inv := by
  have h : k.folded = k.log.length := hc
  refine ⟨by simp [write, h], ?_⟩
  simp only [write, V.read_absorb, read_now hi hc, h]
  rw [show k.log.length + 1 = (k.log ++ [e]).length by simp, List.take_length, S.run_snoc]

theorem write_caughtUp {k : Kept V} (hc : k.CaughtUp) (e : E) : (k.write e).CaughtUp := by
  have h : k.folded = k.log.length := hc
  simp [CaughtUp, write, h]

theorem writeUncertain_inv {k : Kept V} (hi : k.Inv) (e : E) : (k.writeUncertain e).Inv := by
  obtain ⟨hle, hs⟩ := hi
  refine ⟨by simp [writeUncertain]; omega, ?_⟩
  simp [writeUncertain, hs, List.take_append_of_le_length hle]

theorem catchUp_inv {k : Kept V} (hi : k.Inv) : k.catchUp.Inv := by
  refine ⟨le_rfl, ?_⟩
  simp only [catchUp, V.read_absorbAll, hi.2, ← S.run_append, List.take_append_drop, List.take_length]

theorem catchUp_caughtUp (k : Kept V) : k.catchUp.CaughtUp := rfl

/-- What a reader holds: `folded`, and the store's reading. -/
theorem snapshot_consistent {k : Kept V} (hi : k.Inv) {log' : List E} (hg : Grows k.log log') :
    S.run (log'.take k.folded) = V.read k.st := by
  rw [take_stable hg hi.1, hi.2]

end Kept
end Core
