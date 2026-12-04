/-
# Hole 1: a view is any fold

Read again, the proofs of Spec.Hosi, Spec.Reader and Design.Check never look inside `step`.  They use one thing:
the khana is a left fold of the events.  So the khana does not *have* that shape; it *fills* it.  The hole:

    a state, a start, a step          (`Fold`)

and every contract of the architecture (the invariant on `folded`, the uncertain write, the catch-up, the
reader's cut) is proved here once, for whatever fills it.  The registry of Design 3 was a second filler, and its
proofs repeated those of the khana; here they come for nothing.  Two fillers are one (`Fold.prod`), kept under one
`folded` in one transaction.  Waiting: a words/full-text index, counts, anything a query wants kept ready.
-/
import Hosigraph.Design.Ids

namespace Spec.Hole
open Spec Spec.Design

structure Fold (E : Type) where
  St : Type
  init : St
  step : St → E → St

namespace Fold
variable {E : Type}

def run (F : Fold E) (es : List E) : F.St := es.foldl F.step F.init

theorem run_append (F : Fold E) (xs ys : List E) : F.run (xs ++ ys) = ys.foldl F.step (F.run xs) := by
  simp [run, List.foldl_append]

theorem run_snoc (F : Fold E) (xs : List E) (e : E) : F.run (xs ++ [e]) = F.step (F.run xs) e := by
  simp [run_append]

/-- Two views, kept together. -/
def prod (F G : Fold E) : Fold E where
  St := F.St × G.St
  init := (F.init, G.init)
  step := fun s e => (F.step s.1 e, G.step s.2 e)

theorem prod_run (F G : Fold E) (es : List E) : (F.prod G).run es = (F.run es, G.run es) := by
  unfold run
  induction es using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs e ih =>
    rw [List.foldl_append, List.foldl_append, List.foldl_append, ih]; rfl

end Fold

/-- A log and a view kept beside it, with how many events the view has folded. -/
structure Kept {E : Type} (F : Fold E) where
  events : List E
  st : F.St
  folded : Nat

namespace Kept
variable {E : Type} {F : Fold E}

def Inv (k : Kept F) : Prop := k.folded ≤ k.events.length ∧ k.st = F.run (k.events.take k.folded)

def write (k : Kept F) (e : E) : Kept F := ⟨k.events ++ [e], F.step k.st e, k.folded + 1⟩
def writeUncertain (k : Kept F) (e : E) : Kept F := { k with events := k.events ++ [e] }
def catchUp (k : Kept F) : Kept F :=
  ⟨k.events, (k.events.drop k.folded).foldl F.step k.st, k.events.length⟩

theorem write_inv {k : Kept F} (hi : k.Inv) (hc : k.folded = k.events.length) (e : E) : (k.write e).Inv := by
  obtain ⟨-, hs⟩ := hi
  refine ⟨by simp [write, hc], ?_⟩
  simp only [write, hs, hc]
  rw [List.take_length, show k.events.length + 1 = (k.events ++ [e]).length by simp, List.take_length,
    Fold.run_snoc]

theorem writeUncertain_inv {k : Kept F} (hi : k.Inv) (e : E) : (k.writeUncertain e).Inv := by
  obtain ⟨hle, hs⟩ := hi
  refine ⟨by simp [writeUncertain]; omega, ?_⟩
  simp [writeUncertain, hs, List.take_append_of_le_length hle]

theorem catchUp_truth {k : Kept F} (hi : k.Inv) : k.catchUp.st = F.run k.events := by
  obtain ⟨-, hs⟩ := hi
  simp only [catchUp, hs, ← Fold.run_append, List.take_append_drop]

/-- The reader's cut, for any view: events read later, up to the cut, are those the view folded. -/
theorem cut_consistent {k : Kept F} (hi : k.Inv) {es' : List E} (hg : k.events <+: es') :
    F.run (es'.take k.folded) = k.st := by
  obtain ⟨t, rfl⟩ := hg
  rw [List.take_append_of_le_length hi.1, hi.2]

end Kept

/-! The fillers we already had. -/

def khana (s : Schema) : Fold Op := ⟨Facts, Facts.empty, step s⟩
theorem khana_run (s : Schema) (es : List Op) : (khana s).run es = fold s es := rfl

def registryF : Fold Op := ⟨Registry, Registry.empty, Registry.step⟩
theorem registryF_run (es : List Op) : registryF.run es = registry es := rfl

/-- The khana and the registry, one view: every theorem above holds for the pair. -/
def khanaAndRegistry (s : Schema) : Fold Op := (khana s).prod registryF

end Spec.Hole
