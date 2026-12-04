/-
# The khana: last-writer-wins, one key per fact

What the khana keeps of a fact (e, a, v) is a cell of two numbers, each only raised: the stamp of the fact's last
event (2·seq + 1 for a create, 2·seq for a delete) and the seq of its last create.  Khanas join cell by cell, by
the larger number: a commutative monoid, and each logged operation is one element touching one key (`cellOf`).

For a store this says: `put k (max (get k) c)`, one key per write, nothing read but that key.  A fact holds when
its last event is a create and, for a one-valued attribute, its last create is the newest of (e, a) (`holds`).

`lww_correct`: for any log whose seqs increase, this khana says what Spec's sequential fold says.  The rest is
Core: any order, any chunking, any number of threads (`khana_chunks`).
-/
import Hosigraph.Impl.Event

namespace Impl
open Spec Core

/-- What the khana keeps of one fact: the stamp of its last event, the seq of its last create. -/
abbrev Cell := Nat × Nat

def Lww := EId → Attr → Val → Cell

def Lww.join (x y : Lww) : Lww := fun e a v => (max (x e a v).1 (y e a v).1, max (x e a v).2 (y e a v).2)
def Lww.zero : Lww := fun _ _ _ => (0, 0)

instance : CommMonoid Lww where
  mul := Lww.join
  one := Lww.zero
  mul_assoc x y z := funext fun e => funext fun a => funext fun v => by
    simp only [HMul.hMul, Lww.join, Nat.max_assoc]
  one_mul x := funext fun e => funext fun a => funext fun v => by
    change (max 0 (x e a v).1, max 0 (x e a v).2) = x e a v; simp
  mul_one x := funext fun e => funext fun a => funext fun v => by
    change (max (x e a v).1 0, max (x e a v).2 0) = x e a v; simp
  mul_comm x y := funext fun e => funext fun a => funext fun v => by
    simp only [HMul.hMul, Lww.join, Nat.max_comm]

theorem Lww.mul_apply (x y : Lww) (e : EId) (a : Attr) (v : Val) :
    (x * y) e a v = (max (x e a v).1 (y e a v).1, max (x e a v).2 (y e a v).2) := rfl

theorem Lww.one_apply (e : EId) (a : Attr) (v : Val) : (1 : Lww) e a v = (0, 0) := rfl

/-- One stamped event, as a khana. -/
def cellOf : Nat × Op → Lww
  | (n, .create e a v) => fun e' a' v' => if e' = e ∧ a' = a ∧ v' = v then (2 * n + 1, n) else (0, 0)
  | (n, .delete e a v) => fun e' a' v' => if e' = e ∧ a' = a ∧ v' = v then (2 * n, 0) else (0, 0)

abbrev lwwS : Summary (Nat × Op) := ⟨Lww, cellOf⟩

/-- A fact holds: its last event is a create, and for a one-valued attribute its last create is the newest of
(e, a). -/
def holds (s : Schema) (st : Lww) (e : EId) (a : Attr) (v : Val) : Prop :=
  (st e a v).1 % 2 = 1 ∧ (s.card a = .one → ∀ w, (st e a w).2 ≤ (st e a v).2)

theorem holds_congr {s : Schema} {st st' : Lww} {e : EId} {a : Attr} {v : Val}
    (h1 : (st' e a v).1 = (st e a v).1) (h2 : ∀ w, (st' e a w).2 = (st e a w).2) :
    holds s st' e a v ↔ holds s st e a v := by
  simp [holds, h1, h2]

/-- Every number below the next seq. -/
def Bounded (st : Lww) (n : Nat) : Prop := ∀ e a v, (st e a v).1 < 2 * n ∧ (st e a v).2 < n

theorem at_create {st : Lww} {n : Nat} (hb : Bounded st n) (e : EId) (a : Attr) (v : Val)
    (e' : EId) (a' : Attr) (v' : Val) :
    (st * cellOf (n, .create e a v)) e' a' v' =
      if e' = e ∧ a' = a ∧ v' = v then (2 * n + 1, n) else st e' a' v' := by
  rw [Lww.mul_apply]
  obtain ⟨h1, h2⟩ := hb e' a' v'
  by_cases h : e' = e ∧ a' = a ∧ v' = v
  · simp only [cellOf, ite_eq_left h]
    rw [Nat.max_eq_right (by omega), Nat.max_eq_right (by omega)]
  · simp only [cellOf, ite_eq_right h, Nat.max_zero]

theorem at_delete {st : Lww} {n : Nat} (hb : Bounded st n) (e : EId) (a : Attr) (v : Val)
    (e' : EId) (a' : Attr) (v' : Val) :
    (st * cellOf (n, .delete e a v)) e' a' v' =
      if e' = e ∧ a' = a ∧ v' = v then (2 * n, (st e' a' v').2) else st e' a' v' := by
  rw [Lww.mul_apply]
  obtain ⟨h1, -⟩ := hb e' a' v'
  by_cases h : e' = e ∧ a' = a ∧ v' = v
  · simp only [cellOf, ite_eq_left h, Nat.max_zero]
    rw [Nat.max_eq_right (by omega)]
  · simp only [cellOf, ite_eq_right h, Nat.max_zero]

/-- One operation, absorbed at a seq above everything kept, does what Spec's `step` does. -/
theorem lww_step {s : Schema} {st : Lww} {f : Facts} {n : Nat} (hb : Bounded st n)
    (hh : ∀ e a v, holds s st e a v ↔ f e a v = true) (o : Op) :
    Bounded (st * cellOf (n, o)) (n + 1) ∧
      ∀ e a v, holds s (st * cellOf (n, o)) e a v ↔ step s f o e a v = true := by
  cases o with
  | create e a v =>
    have hat := at_create hb e a v
    refine ⟨fun e' a' v' => ?_, fun e' a' v' => ?_⟩
    · rw [hat]; split
      · simp; omega
      · obtain ⟨h1, h2⟩ := hb e' a' v'; omega
    · simp only [step]
      by_cases hk : e' = e ∧ a' = a
      · obtain ⟨rfl, rfl⟩ := hk
        by_cases hv : v' = v
        · subst hv
          simp only [and_self, ite_true, beq_self_eq_true, Bool.true_or, iff_true]
          refine ⟨by rw [hat]; simp, fun _ w => ?_⟩
          rw [hat, hat]
          by_cases hw : w = v'
          · simp [hw]
          · simp only [hw, and_false, ite_false, and_self, ite_true]; exact (hb e' a' w).2.le
        · have hvb : (v' == v) = false := by simp [hv]
          simp only [and_self, ite_true, hvb, Bool.false_or]
          cases hc : s.card a' with
          | one =>
            simp only [show decide (Card.one = Card.many) = false from rfl, Bool.false_and,
              Bool.false_eq_true, iff_false]
            rintro ⟨-, hm⟩
            have := hm hc v
            rw [hat, hat] at this
            simp only [and_self, ite_true, hv, and_false, ite_false] at this
            exact absurd this (Nat.not_le.2 (hb e' a' v').2)
          | many =>
            simp only [decide_true, Bool.true_and]
            rw [← hh, holds, holds, hat]
            simp [hv, hc]
      · have hne : ∀ w, ¬ (e' = e ∧ a' = a ∧ w = v) := fun w h => hk ⟨h.1, h.2.1⟩
        rw [ite_eq_right hk, ← hh]
        exact holds_congr (by rw [hat, ite_eq_right (hne v')]) (fun w => by rw [hat, ite_eq_right (hne w)])
  | delete e a v =>
    have hat := at_delete hb e a v
    refine ⟨fun e' a' v' => ?_, fun e' a' v' => ?_⟩
    · rw [hat]; obtain ⟨h1, h2⟩ := hb e' a' v'; split
      · simp; omega
      · omega
    · have h2 : ∀ w, ((st * cellOf (n, .delete e a v)) e' a' w).2 = (st e' a' w).2 := by
        intro w; rw [hat]; split <;> rfl
      simp only [step]
      by_cases hk : e' = e ∧ a' = a ∧ v' = v
      · rw [ite_eq_left hk]
        simp only [holds, hat, ite_eq_left hk, Bool.false_eq_true, iff_false, not_and]
        intro h; omega
      · rw [ite_eq_right hk, ← hh]
        exact holds_congr (by rw [hat, ite_eq_right hk]) h2


theorem Bounded.mono {st : Lww} {n m : Nat} (h : Bounded st n) (hle : n ≤ m) : Bounded st m :=
  fun e a v => by have := h e a v; omega

/-- The khana says what the fold says, for any log whose seqs increase. -/
theorem lww_correct (s : Schema) (rs : List (Nat × Op)) (B : Nat) (h : Seqs rs B) (hB : 1 ≤ B) :
    Bounded (lwwS.run rs) B ∧ ∀ e a v, holds s (lwwS.run rs) e a v ↔ fold s (rs.map Prod.snd) e a v = true := by
  induction rs using List.reverseRecOn generalizing B with
  | nil =>
    refine ⟨fun e a v => ?_, fun e a v => ?_⟩
    · show (0 : Nat) < 2 * B ∧ (0 : Nat) < B; omega
    · show holds s (1 : Lww) e a v ↔ _
      simp [holds, Lww.one_apply, fold, Facts.empty]
  | append_singleton xs r ih =>
    obtain ⟨m, o⟩ := r
    obtain ⟨hx, hm, hmB⟩ := h.snoc_inv
    obtain ⟨hb, hh⟩ := ih m hx hm
    obtain ⟨hb', hh'⟩ := lww_step hb hh o
    rw [Summary.run_snoc, List.map_append, List.map_singleton, fold_snoc]
    exact ⟨hb'.mono hmB, hh'⟩

theorem lwwS_comm : lwwS.Comm := fun (a b : Lww) => mul_comm a b

/-- Chunks, each folded alone, in any grouping and order, joined: the same khana. -/
theorem khana_chunks (s : Schema) (rs : List (Nat × Op)) (B : Nat) (h : Seqs rs B) (hB : 1 ≤ B)
    (chunks : List (List (Nat × Op))) (hp : rs.Perm chunks.flatten) (e : EId) (a : Attr) (v : Val) :
    holds s (chunks.map lwwS.run).prod e a v ↔ fold s (rs.map Prod.snd) e a v = true := by
  rw [← lwwS.run_flatten, ← lwwS.run_perm lwwS_comm hp]; exact (lww_correct s rs B h hB).2 e a v

/-- An absorbed operation changes one key. -/
theorem cellOf_other (n : Nat) (o : Op) (e : EId) (a : Attr) (v : Val) (h : eidOf o ≠ e) :
    cellOf (n, o) e a v = (0, 0) := by
  cases o with
  | create e' a' v' => simp only [eidOf] at h; simp [cellOf, Ne.symm h]
  | delete e' a' v' => simp only [eidOf] at h; simp [cellOf, Ne.symm h]

/-- The khana of the log: an erasure is no change to it (erasure is the reader's mask, Impl.Erase). -/
def khanaS : Summary Rec := ⟨Lww, fun | (n, .op o) => cellOf (n, o) | (_, .erase _) => 1⟩

theorem khanaS_run (rs : List Rec) : khanaS.run rs = lwwS.run (opsOf rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨n, o | x⟩ := r
    · rw [Summary.run_cons, ih]; simp [opsOf, Summary.run_cons]; rfl
    · rw [Summary.run_cons, ih]; exact one_mul _

theorem khanaS_comm : khanaS.Comm := fun (a b : Lww) => mul_comm a b

end Impl
