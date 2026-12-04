/-
# Design 2: "caught up" in the type

Today a write is right only after `ensureKhanaLocked` has run, which every write path must remember (a flag,
`hNeedsRecovery`).  Here the two states are two types:

* `Live`: the invariant holds, the khana may be behind (after an uncertain write);
* `Ready`: the khana has every event.  Only a `Ready` can be written.

The one way from `Live` to `Ready` is `catchUp`.  A write path that forgets it does not type-check; there is no
flag to forget.  (In Haskell: a newtype over the handle, made only by the catch-up, taken by every write.)
-/
import Hosigraph.Spec.Refusal

namespace Spec.Design
open Spec

/-- The khana may be behind. -/
def Live := {h : Hosi // h.Inv}
/-- The khana has every event. -/
def Ready := {h : Hosi // h.Inv ∧ h.CaughtUp}

def Ready.toLive (h : Ready) : Live := ⟨h.1, h.2.1⟩

/-- The one way to `Ready`. -/
def Live.catchUp (h : Live) : Ready := ⟨h.1.catchUp, Hosi.catchUp_inv h.2, rfl⟩

def Ready.write (h : Ready) (o : Op) : Ready :=
  ⟨h.1.write o, Hosi.write_inv h.2.1 h.2.2 o, by
    have := h.2.2; simp only [Hosi.CaughtUp] at this ⊢; simp [Hosi.write, this]⟩

/-- The khana's transaction failed or its outcome is unknown: what is left may be behind. -/
def Ready.writeUncertain (h : Ready) (o : Op) : Live := ⟨h.1.writeUncertain o, Hosi.writeUncertain_inv h.2.1 o⟩

def Ready.sealTail (h : Ready) : Ready :=
  ⟨h.1.sealTail, Hosi.sealTail_inv h.2.1, by
    have := h.2.2; simp only [Hosi.CaughtUp] at this ⊢; simpa [Hosi.sealTail] using this⟩

/-- In a `Ready`, the khana is the whole truth, folded. -/
theorem Ready.khana_eq (h : Ready) : h.1.khana = fold h.1.schema h.1.world.events := by
  have hk := h.2.1.2; rw [h.2.2, List.take_length] at hk; exact hk

end Spec.Design
