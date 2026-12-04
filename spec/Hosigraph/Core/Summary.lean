/-
# P2: every view is a summary

A view gives each event an element of a monoid, and the view of a history is their product.  The one fact used
everywhere: a summary turns `++` into `*` (`run_append`), and so

* any cut of the history into pieces, each summarised alone, multiplies back (`run_flatten`): sealing a chunk is
  computing its piece once;
* with a commutative monoid, the order does not matter (`run_perm`): rebuild newest first, chunk by chunk, on many
  threads;
* two views kept together are one, in the product monoid (`pair_run`);
* a fold is a summary, into the monoid of changes of its state (`foldl_eq`), so no view is outside P2.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Prod

namespace Core

structure Summary (E : Type) where
  M : Type
  [mon : Monoid M]
  of : E → M

attribute [instance] Summary.mon

namespace Summary
variable {E : Type}

def run (S : Summary E) (es : List E) : S.M := (es.map S.of).prod

@[simp] theorem run_nil (S : Summary E) : S.run [] = 1 := rfl

theorem run_cons (S : Summary E) (e : E) (es : List E) : S.run (e :: es) = S.of e * S.run es := by
  simp [run]

theorem run_append (S : Summary E) (xs ys : List E) : S.run (xs ++ ys) = S.run xs * S.run ys := by
  simp [run]

theorem run_singleton (S : Summary E) (e : E) : S.run [e] = S.of e := by simp [run]

theorem run_snoc (S : Summary E) (xs : List E) (e : E) : S.run (xs ++ [e]) = S.run xs * S.of e := by
  rw [run_append, run_singleton]

theorem run_flatten (S : Summary E) (chunks : List (List E)) :
    S.run chunks.flatten = (chunks.map S.run).prod := by
  induction chunks with
  | nil => rfl
  | cons c cs ih => simp [run_append, ih]

def Comm (S : Summary E) : Prop := ∀ a b : S.M, a * b = b * a

theorem run_perm (S : Summary E) (comm : S.Comm) {xs ys : List E} (h : xs.Perm ys) : S.run xs = S.run ys := by
  let _ : CommMonoid S.M := { (inferInstance : Monoid S.M) with mul_comm := comm }
  exact (h.map S.of).prod_eq

/-- Two views, one summary. -/
def pair (S T : Summary E) : Summary E := ⟨S.M × T.M, fun e => (S.of e, T.of e)⟩

theorem pair_run (S T : Summary E) (es : List E) : (S.pair T).run es = (S.run es, T.run es) := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [run_cons, ih, run_cons, run_cons]; rfl

theorem pair_comm {S T : Summary E} (hS : S.Comm) (hT : T.Comm) : (S.pair T).Comm :=
  fun a b => Prod.ext (hS a.1 b.1) (hT a.2 b.2)

end Summary

/-- Changes of a state, one after another (`f * g`: first `f`, then `g`). -/
def Change (α : Type) := α → α

instance (α : Type) : Monoid (Change α) where
  mul f g := fun s => g (f s)
  one := fun s => s
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- A fold, as a summary: each event is the change it makes. -/
def ofStep {E σ : Type} (step : σ → E → σ) : Summary E := ⟨Change σ, fun e s => step s e⟩

theorem foldl_eq {E σ : Type} (step : σ → E → σ) (es : List E) (s : σ) :
    es.foldl step s = (ofStep step).run es s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons, ih]; rfl

end Core
