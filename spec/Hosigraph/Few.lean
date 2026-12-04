/-
# Fewer principles

Spec, Design and Hole say many things: a world of chunks, a tail and a generation; three kinds of step; a reader's
`Grows`; the invariant on `folded`; a backend's law; folds; summaries; a world with an erase set; a registry; rules
checked before writing.  Read as mathematics, all of it comes from two principles:

    P1  The history is a list of events, and it only grows: a write appends.
        (Erasing is an event too.)
    P2  Every view is a summary: each event gives an element of a monoid, and the view of a history is their
        product.

Everything below is a consequence, proved from these two and nothing else.

* A fold is a summary, into the monoid of changes of its state (`foldl_eq`).  So the khana, the registry, a rule's
  verdict, a backend's state: each is one summary.  `Fold.run_append`, the root of Kept's invariant, is then just
  that a summary turns `++` into `*` (`fold_append`).
* Two views kept together are one summary into the product monoid (`Summary.pair`).
* Growing is being a prefix, which in a list is being a factor: `w <+: w'` is `∃ z, w' = w ++ z`.  So what a reader
  holds is a factor of what the writer holds (`reader_factor`), and a cut read later reads the same
  (`cut_consistent`).  No generation is needed, for nothing ever shrinks.
* Catching up multiplies by the summary of the events not yet folded (`catchUp_truth`); a write that does not know
  whether it was folded leaves the invariant true (`uncertain_keeps`).
* Erasing is an event; the erased set is a commutative summary (`erasedS`), so it only grows (`erased_grows`).  A
  view under erasure is again a summary, the masked one (`mask_run`), and a newer erase set only takes away
  (`later_sublist`).
* A rule checked before writing is a fold too (`lawfulF`), and a log obeys the rule iff that fold says so
  (`lawful_iff`).  Nothing is ever cut back, so the cut-back of Spec.Refusal is not needed.

What does not follow, and is not meant to: what the khana *says* (`Spec.step`, the cardinalities), the sharing
modes' table, the rule `idOnce`.  These are choices, not principles: P1 and P2 say how any such choice is kept,
read and rebuilt.
-/
import Hosigraph.Hole
import Hosigraph.Spec.Backend
import Mathlib.Algebra.Group.Prod

namespace Spec.Few
open Spec Spec.Hole Spec.Design

variable {E : Type}

theorem _root_.Spec.Hole.Summary.run_cons (S : Summary E) (e : E) (es : List E) : S.run (e :: es) = S.of e * S.run es := by
  simp [Summary.run]

/-! ## A fold is a summary -/

/-- Changes of a state, one after another: a monoid (`f * g` is first `f`, then `g`). -/
def Change (α : Type) := α → α

instance (α : Type) : Monoid (Change α) where
  mul f g := fun s => g (f s)
  one := fun s => s
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

theorem Change.mul_apply {α : Type} (f g : Change α) (s : α) : (f * g) s = g (f s) := rfl

/-- A fold, read as a summary: each event is the change it makes. -/
def asSummary (F : Fold E) : Summary E := ⟨Change F.St, fun e s => F.step s e⟩

theorem foldl_eq (F : Fold E) (es : List E) (s : F.St) : es.foldl F.step s = (asSummary F).run es s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons, ih]; rfl

theorem run_eq (F : Fold E) (es : List E) : F.run es = (asSummary F).run es F.init := foldl_eq F es F.init

/-- Hole 1's `run_append`, from P2. -/
theorem fold_append (F : Fold E) (xs ys : List E) : F.run (xs ++ ys) = ys.foldl F.step (F.run xs) := by
  rw [run_eq, foldl_eq, run_eq]
  exact congrArg (fun c : Change F.St => c F.init) ((asSummary F).run_append xs ys)

/-- The khana is one summary. -/
theorem khana_summary (s : Schema) (ops : List Op) : fold s ops = (asSummary (khana s)).run ops Facts.empty :=
  run_eq (khana s) ops

/-- So is the registry. -/
theorem registry_summary (ops : List Op) : registry ops = (asSummary registryF).run ops Registry.empty :=
  run_eq registryF ops

/-- A backend's law says its state, read, changes as the khana does; so it answers the fold. -/
theorem map_run (F G : Fold E) (φ : F.St → G.St) (h0 : φ F.init = G.init)
    (h1 : ∀ s e, φ (F.step s e) = G.step (φ s) e) (es : List E) : φ (F.run es) = G.run es := by
  induction es using List.reverseRecOn with
  | nil => exact h0
  | append_singleton xs e ih => rw [Fold.run_snoc, Fold.run_snoc, h1, ih]

theorem backend_answers {s : Schema} (B : Backend s) (ops : List Op) :
    B.view (ops.foldl B.apply B.empty) = fold s ops :=
  map_run ⟨B.St, B.empty, B.apply⟩ (khana s) B.view B.view_empty B.view_apply ops

/-! ## Two views are one -/

def _root_.Spec.Hole.Summary.pair (S T : Summary E) : Summary E := ⟨S.M × T.M, fun e => (S.of e, T.of e)⟩

theorem _root_.Spec.Hole.Summary.pair_run (S T : Summary E) (es : List E) : (S.pair T).run es = (S.run es, T.run es) := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [Summary.run_cons, ih, Summary.run_cons, Summary.run_cons]; rfl

/-! ## Growing is being a prefix: a reader holds a factor -/

/-- What a reader holds is a factor of what the writer holds. -/
theorem reader_factor (S : Summary E) {w w' : List E} (h : w <+: w') : ∃ z, S.run w' = S.run w * S.run z := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨z, S.run_append w z⟩

/-- A cut at `n`, read again after any growth, reads the same. -/
theorem cut_consistent (S : Summary E) {w w' : List E} (h : w <+: w') {n : Nat} (hn : n ≤ w.length) :
    S.run (w'.take n) = S.run (w.take n) := by
  obtain ⟨z, rfl⟩ := h
  rw [List.take_append_of_le_length hn]

/-! ## Kept views: catching up is multiplying -/

/-- A view of the first `n` events, times the view of the rest, is the view of all. -/
theorem catchUp_truth (S : Summary E) (es : List E) (n : Nat) :
    S.run (es.take n) * S.run (es.drop n) = S.run es := by
  rw [← Summary.run_append, List.take_append_drop]

/-- An event logged but perhaps not folded leaves the invariant true. -/
theorem uncertain_keeps (S : Summary E) {es : List E} {n : Nat} {st : S.M} (hn : n ≤ es.length)
    (h : st = S.run (es.take n)) (e : E) : st = S.run ((es ++ [e]).take n) := by
  rw [List.take_append_of_le_length hn, h]

/-! ## Erasing is an event -/

inductive Ev
  | op (o : Op)
  | erase (x : EId)

def ops : List Ev → List Op := List.filterMap fun | .op o => some o | .erase _ => none

/-- Which ids are erased: a commutative summary. -/
def erasedS : Summary Ev := ⟨Seen, fun | .op _ => 1 | .erase x => fun e => e == x⟩

theorem erased_grows (h z : List Ev) (x : EId) (hx : erasedS.run h x = true) : erasedS.run (h ++ z) x = true := by
  rw [Summary.run_append]
  show (erasedS.run h x || erasedS.run z x) = true
  simp [hx]

/-- A view with the erased ids masked out: a summary again. -/
def mask (X : Seen) (S : Summary Op) : Summary Ev :=
  ⟨S.M, fun | .op o => if X (OpOf.eid o) = true then 1 else S.of o | .erase _ => 1⟩

theorem mask_run (X : Seen) (S : Summary Op) (h : List Ev) :
    (mask X S).run h = S.run ((ops h).filter fun o => !X (OpOf.eid o)) := by
  induction h with
  | nil => rfl
  | cons ev h ih =>
    rw [Summary.run_cons, ih]
    cases ev with
    | op o =>
      by_cases hx : X (OpOf.eid o) = true
      · simp only [mask, hx, ite_true]
        exact (one_mul _).trans (by simp [ops, hx])
      · simp only [mask, hx]
        simp [ops, hx, Summary.run_cons]
        rfl
    | erase x => exact one_mul _

/-- What anyone sees at a history: the view, masked by the erasures in that history. -/
def seeAt (S : Summary Op) (h : List Ev) : S.M := (mask (erasedS.run h) S).run h

theorem seeAt_eq (S : Summary Op) (h : List Ev) :
    seeAt S h = S.run ((ops h).filter fun o => !erasedS.run h (OpOf.eid o)) :=
  mask_run _ S h

/-- A newer erase set only takes away. -/
theorem later_sublist (h z : List Ev) :
    List.Sublist ((ops h).filter fun o => !erasedS.run (h ++ z) (OpOf.eid o))
      ((ops h).filter fun o => !erasedS.run h (OpOf.eid o)) := by
  apply List.monotone_filter_right
  intro o ho
  cases h1 : erasedS.run h (OpOf.eid o)
  · rfl
  · simp [erased_grows h z _ h1] at ho

/-! ## A rule is a fold too -/

/-- Fold the facts and, beside them, whether every event so far was allowed. -/
def lawfulF (s : Schema) (ok : Check) : Fold Op :=
  ⟨Facts × Prop, (Facts.empty, True), fun st o => (step s st.1 o, st.2 ∧ ok st.1 o)⟩

theorem lawfulF_fst (s : Schema) (ok : Check) (es : List Op) : ((lawfulF s ok).run es).1 = fold s es := by
  induction es using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs o ih => rw [Fold.run_snoc, fold_snoc, ← ih]; rfl

theorem lawful_iff (s : Schema) (ok : Check) (es : List Op) :
    Lawful (ok.onEvents s) es ↔ ((lawfulF s ok).run es).2 := by
  induction es using List.reverseRecOn with
  | nil => exact ⟨fun _ => trivial, fun _ => .nil⟩
  | append_singleton xs o ih =>
    rw [Fold.run_snoc]
    show _ ↔ ((lawfulF s ok).run xs).2 ∧ ok ((lawfulF s ok).run xs).1 o
    rw [lawfulF_fst, ← ih]
    constructor
    · intro hl
      generalize hx : xs ++ [o] = l at hl
      cases hl with
      | nil => simp at hx
      | snoc h1 h2 =>
        obtain ⟨rfl, hh⟩ := List.append_inj' hx rfl
        simp only [List.cons.injEq, and_true] at hh
        subst hh
        exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact .snoc h1 h2

end Spec.Few
