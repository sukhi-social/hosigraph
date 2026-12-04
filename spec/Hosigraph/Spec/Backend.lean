/-
# Backends: any store whose view is the fold

The khana is kept by a backend (Datalevin in a JVM, Datalevin through its REPL, khana-rkt).  The rest of
hosigraph needs one thing of a backend: that what it answers is the fold of the events it was given.  That is a
law of a record of functions, and every result about the khana holds for every backend that keeps it, with no
case on which backend it is.
-/
import Hosigraph.Spec.Khana

namespace Spec

structure Backend (s : Schema) where
  St : Type
  empty : St
  apply : St → Op → St
  view : St → Facts
  view_empty : view empty = Facts.empty
  view_apply : ∀ st o, view (apply st o) = step s (view st) o

namespace Backend
variable {s : Schema} (B : Backend s)

theorem view_foldl (ops : List Op) (st : B.St) :
    B.view (ops.foldl B.apply st) = ops.foldl (step s) (B.view st) := by
  induction ops generalizing st with
  | nil => rfl
  | cons o os ih => simp [List.foldl_cons, ih, B.view_apply]

/-- Every backend answers the fold. -/
theorem view_fold (ops : List Op) : B.view (ops.foldl B.apply B.empty) = fold s ops := by
  rw [view_foldl, B.view_empty]; rfl

/-- The present kept as it is (khana-rkt's indexes, Datalevin's). -/
def direct (s : Schema) : Backend s where
  St := Facts
  empty := Facts.empty
  apply := step s
  view := id
  view_empty := rfl
  view_apply := fun _ _ => rfl

/-- The events kept, folded when read (what the chunks alone are: the khana rebuilt at every read). -/
def replay (s : Schema) : Backend s where
  St := List Op
  empty := []
  apply := fun ops o => ops ++ [o]
  view := fold s
  view_empty := rfl
  view_apply := fun ops o => fold_snoc s ops o

/-- Two backends given the same events answer alike. -/
theorem agree (B C : Backend s) (ops : List Op) :
    B.view (ops.foldl B.apply B.empty) = C.view (ops.foldl C.apply C.empty) := by
  rw [view_fold, view_fold]

end Backend
end Spec
