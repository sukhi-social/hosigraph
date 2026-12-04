/-
# The registry: first-writer-wins, one key per public id

Design 3's registry (a public id goes to the entity it was first given to, and is never forgotten) was a fold.
With seqs it is a commutative summary, like the khana: per public id, keep the binding with the smallest seq
(`pick`).  `registry_correct`: it says what Design 3's fold says, for any log whose seqs increase.  So every view
hosigraph keeps (khana, registry, erased set) is commutative, and the whole state can be rebuilt in any order.
-/
import Hosigraph.Impl.Erase
import Hosigraph.Design.Registry

namespace Impl
open Spec Core Spec.Design

/-- The smaller binding: by seq, then by entity. -/
def pick : Option (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat)
  | none, y => y
  | some x, none => some x
  | some x, some y => if x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2) then some x else some y

theorem pick_none (x : Option (Nat × Nat)) : pick x none = x := by cases x <;> rfl

def First := PubId → Option (Nat × Nat)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
set_option linter.unusedSimpArgs false in
instance : CommMonoid First where
  mul a b := fun p => pick (a p) (b p)
  one := fun _ => none
  mul_assoc a b c := funext fun p => by
    show pick (pick (a p) (b p)) (c p) = pick (a p) (pick (b p) (c p))
    rcases a p with _ | ⟨i, x⟩ <;> rcases b p with _ | ⟨j, y⟩ <;> rcases c p with _ | ⟨k, z⟩ <;>
      simp only [pick] <;> split_ifs <;> (try simp only [pick]) <;> (try split_ifs) <;>
      (try dsimp only at *) <;> first | rfl | (simp only [Option.some.injEq, Prod.mk.injEq]; constructor <;> omega) | (exfalso; omega)
  one_mul a := rfl
  mul_one a := funext fun p => pick_none (a p)
  mul_comm a b := funext fun p => by
    show pick (a p) (b p) = pick (b p) (a p)
    rcases a p with _ | ⟨i, x⟩ <;> rcases b p with _ | ⟨j, y⟩ <;> simp only [pick] <;> split_ifs <;>
      (try dsimp only at *) <;> first | rfl | (simp only [Option.some.injEq, Prod.mk.injEq]; constructor <;> omega) | (exfalso; omega)

theorem First.mul_apply (a b : First) (p : PubId) : (a * b) p = pick (a p) (b p) := rfl

def firstOf : Nat × Op → First
  | (n, .create e a v) => fun q => if a = idAttr ∧ q = v then some (n, e) else none
  | (_, .delete _ _ _) => fun _ => none

abbrev regS : Summary (Nat × Op) := ⟨First, firstOf⟩

theorem registry_correct (rs : List (Nat × Op)) (B : Nat) (h : Seqs rs B) :
    (∀ p k e, regS.run rs p = some (k, e) → k < B) ∧
      ∀ p, registry (rs.map Prod.snd) p = (regS.run rs p).map Prod.snd := by
  induction rs using List.reverseRecOn generalizing B with
  | nil => exact ⟨fun _ _ _ h => (nomatch h), fun _ => rfl⟩
  | append_singleton xs r ih =>
    obtain ⟨m, o⟩ := r
    obtain ⟨hx, -, hmB⟩ := h.snoc_inv
    obtain ⟨hb, hr⟩ := ih m hx
    rw [Summary.run_snoc, List.map_append, List.map_singleton, registry_snoc]
    cases o with
    | delete e a v =>
      refine ⟨fun p k e' he => ?_, fun p => ?_⟩
      · rw [First.mul_apply] at he
        exact (hb p k e' (by simpa [firstOf, pick_none] using he)).trans hmB
      · rw [First.mul_apply]; simp [Registry.step, firstOf, pick_none, hr]
    | create e a v =>
      refine ⟨fun p k e' he => ?_, fun p => ?_⟩
      · rw [First.mul_apply] at he
        simp only [firstOf] at he
        split_ifs at he with hq
        · rcases hrp : regS.run xs p with _ | ⟨k0, e0⟩ <;> rw [hrp] at he <;> simp only [pick] at he
          · cases he; omega
          · have := hb p k0 e0 hrp
            split_ifs at he <;> cases he <;> omega
        · rw [pick_none] at he; exact (hb p k e' he).trans hmB
      · rw [First.mul_apply]
        simp only [Registry.step, firstOf, hr]
        by_cases hq : a = idAttr ∧ p = v
        · obtain ⟨rfl, rfl⟩ := hq
          rcases hrp : regS.run xs p with _ | ⟨k0, e0⟩
          · simp [pick]
          · have := hb p k0 e0 hrp
            simp [pick, this]
        · have : ¬ (a = idAttr ∧ (regS.run xs v).map Prod.snd = none ∧ p = v) := fun h => hq ⟨h.1, h.2.2⟩
          rw [ite_eq_right_iff.mpr (fun h => absurd h this), ite_eq_right_iff.mpr (fun h => absurd h hq), pick_none]

theorem regS_comm : regS.Comm := fun (a b : First) => mul_comm a b

/-- The registry of the log. -/
def registryS : Summary Rec := ⟨First, fun | (n, .op o) => firstOf (n, o) | (_, .erase _) => 1⟩

theorem registryS_run (rs : List Rec) : registryS.run rs = regS.run (opsOf rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨n, o | x⟩ := r
    · rw [Summary.run_cons, ih]; simp [opsOf, Summary.run_cons]; rfl
    · rw [Summary.run_cons, ih]; exact one_mul _

theorem registryS_comm : registryS.Comm := fun (a b : First) => mul_comm a b

end Impl
