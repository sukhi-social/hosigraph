/-
# The libraries, joined to the core

CSLib, joined to the core (the other libraries load together in `Hosigraph/Libs.lean`).  The first joint: P1
read as CSLib's labelled transition system (`historyLTS`).  The writer's runs are exactly the appends (`mtr_iff`),
so CSLib's simulations, bisimulations and trace equivalences apply to hosigraph's history.  The second
(`Lib/Refine`): the implementation is weakly bisimilar to the truth.  The third (`Lib/Consistency`): the
reader's promise placed in CSLib's consistency hierarchy.  The fourth (`Lib/Divergence`): a long read
under a busy writer, on CSLib's infinite executions: without a pin it may never finish, with one it does.  The fifth (`Lib/Cost`): what `highestIn` costs, counted with CSLib's `TimeM`.
-/
import Hosigraph.Core
import Cslib.Foundations.Semantics.LTS.Bisimulation
import Hosigraph.Lib.Refine
import Hosigraph.Lib.Consistency
import Hosigraph.Lib.Divergence
import Hosigraph.Lib.Cost

namespace Core
open Cslib

/-- P1 as a transition system: a step appends one event. -/
def historyLTS (E : Type) : LTS (List E) E := ⟨fun w e w' => w' = w ++ [e]⟩

/-- A run of the history from `w` along `es` ends at `w ++ es`, and only there. -/
theorem mtr_iff {E : Type} (w : List E) (es : List E) (w' : List E) :
    (historyLTS E).MTr w es w' ↔ w' = w ++ es := by
  induction es generalizing w with
  | nil => simp [eq_comm]
  | cons e es ih =>
    rw [LTS.MTr.cons_iff]
    constructor
    · rintro ⟨s, rfl, h⟩; rw [ih] at h; simp [h]
    · rintro rfl; exact ⟨w ++ [e], rfl, by rw [ih]; simp⟩

/-- So every run grows the history (P1, from the transition system's side). -/
theorem mtr_grows {E : Type} {w w' : List E} {es : List E} (h : (historyLTS E).MTr w es w') : Grows w w' := by
  rw [mtr_iff] at h; exact ⟨es, h.symm⟩

end Core
