/-
# Hole 3: erase as data, and the world grows only

In the model erase was the one step that does not grow the world, paid for with a generation.  But the code does
not erase that way: it writes down which ids are gone (Erase.hs, an `EraseSet` that only grows), every reader asks
that set first, and rewriting chunks is a later clean-up.  Taken as it is, the world is two things that only grow:

    the log, and the set of erased ids

and what anyone sees is the log with the erased ids masked out.  Every step grows both (`Step.grows`): there is
no exception left.  A reader's cut is two numbers' worth: F, and the erase set it read.  With both fixed, what it
reads later is what it read (`cut_consistent`); a newer erase set only takes away (`later_sublist`): forgetting is
monotone.  The generation is then needed only for the files (a chunk rewritten in the clean-up), not for the
logic.
-/
import Hosigraph.Hole.Summary

namespace Spec.Hole
open Spec

structure World where
  log : List Op
  erased : EId → Bool

def visible (log : List Op) (erased : EId → Bool) : List Op := log.filter (fun o => !erased (OpOf.eid o))

def Grows (w w' : World) : Prop := w.log <+: w'.log ∧ ∀ e, w.erased e = true → w'.erased e = true

inductive Step : World → World → Prop
  | append (w : World) (o : Op) : Step w ⟨w.log ++ [o], w.erased⟩
  | erase (w : World) (x : EId) : Step w ⟨w.log, fun e => w.erased e || e == x⟩

theorem Step.grows {w w' : World} : Step w w' → Grows w w' := by
  rintro (_ | _)
  · exact ⟨⟨_, rfl⟩, fun _ h => h⟩
  · exact ⟨List.prefix_refl _, fun _ h => by simp [h]⟩

theorem Grows.trans {a b c : World} (h1 : Grows a b) (h2 : Grows b c) : Grows a c :=
  ⟨h1.1.trans h2.1, fun e h => h2.2 e (h1.2 e h)⟩

theorem Steps.grows {w w' : World} (h : Relation.ReflTransGen Step w w') : Grows w w' := by
  induction h with
  | refl => exact ⟨List.prefix_refl _, fun _ h => h⟩
  | tail _ hs ih => exact ih.trans hs.grows

/-- What a reader reads: the log up to its cut F, masked by the erase set it holds. -/
def readCut (w : World) (F : Nat) (erased : EId → Bool) : List Op := visible (w.log.take F) erased

/-- With F and the erase set fixed, any later world reads the same, whatever was written or erased since. -/
theorem cut_consistent {w w' : World} (h : Relation.ReflTransGen Step w w') {F : Nat} (hF : F ≤ w.log.length) :
    readCut w' F w.erased = readCut w F w.erased := by
  obtain ⟨⟨t, ht⟩, -⟩ := Steps.grows h
  simp [readCut, ← ht, List.take_append_of_le_length hF]

/-- With the newer erase set, the same cut only loses events. -/
theorem later_sublist {w w' : World} (h : Relation.ReflTransGen Step w w') {F : Nat} (hF : F ≤ w.log.length) :
    List.Sublist (readCut w' F w'.erased) (readCut w F w.erased) := by
  obtain ⟨⟨t, ht⟩, he⟩ := Steps.grows h
  simp only [readCut, visible, ← ht, List.take_append_of_le_length hF]
  apply List.monotone_filter_right
  intro o ho
  cases h1 : w.erased (OpOf.eid o)
  · rfl
  · simp [he _ h1] at ho

end Spec.Hole
