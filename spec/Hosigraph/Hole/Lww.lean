/-
# The waiting filler: the khana as last-writer-wins

Hole 2 asked whether the khana itself is a commutative summary.  It is, once each fact keeps its seq.  For each
fact (e, a, v) the khana keeps two numbers, each only ever raised:

* the stamp of its last event: 2·seq + 1 for a create, 2·seq for a delete (0: none);
* the seq of its last create (0: none).

Two such khanas join by taking the larger of each number: a commutative monoid (`Lww`), in which every event of
the log is one element (`cellOf`), stamped with its seq.  A fact holds when its last event is a create, and, for a
one-valued attribute, when its last create is the newest among the values of (e, a) (`holds`).

`lww_correct`: for every log, this khana says what the fold of Spec.Khana says.  Then, from Hole 2, with no more
proof:

* `khana_any_order`: from the stamped events in any order;
* `khana_chunks`: from chunks, each folded alone, in any grouping and any order (by kind and month, as
  Chunk.hs groups them), the pieces joined;
* `khana_backfill`: newest first (Backfill.hs);
* `khana_halves`: two halves folded side by side, then joined (a parallel rebuild).

In a store, per (e, a, v) the last event's stamp, and per (e, a) of a one-valued attribute the value with the newest
create: both are kept by "take the larger", so a write never reads before it writes, and a rebuild may go in any
order and on as many threads as there are.
-/
import Hosigraph.Hole.Summary

namespace Spec.Hole
open Spec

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

theorem lwwS_comm : ∀ a b : lwwS.M, a * b = b * a := fun (a b : Lww) => mul_comm a b

/-- The events with their seqs (the n-th has seq n+1). -/
def stamped (ops : List Op) : List (Nat × Op) := ops.mapIdx fun i o => (i + 1, o)

theorem stamped_snoc (xs : List Op) (o : Op) :
    stamped (xs ++ [o]) = stamped xs ++ [(xs.length + 1, o)] := by
  simp [stamped, List.mapIdx_append]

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

/-- The khana as last-writer-wins says what the fold says. -/
theorem lww_correct (s : Schema) (ops : List Op) :
    Bounded (lwwS.run (stamped ops)) (ops.length + 1) ∧
    ∀ e a v, holds s (lwwS.run (stamped ops)) e a v ↔ fold s ops e a v = true := by
  induction ops using List.reverseRecOn with
  | nil =>
    refine ⟨fun e a v => ?_, fun e a v => ?_⟩
    · simp [Summary.run, stamped, Lww.one_apply, lwwS]
    · simp [Summary.run, stamped, holds, Lww.one_apply, lwwS, fold, Facts.empty]
  | append_singleton xs o ih =>
    obtain ⟨hb, hh⟩ := ih
    have hrun : lwwS.run [(xs.length + 1, o)] = cellOf (xs.length + 1, o) := by
      simp [Summary.run, lwwS]
    rw [stamped_snoc, Summary.run_append, hrun, fold_snoc, List.length_append, List.length_singleton]
    generalize lwwS.run (stamped xs) = st at hb hh
    generalize xs.length + 1 = n at hb hh
    generalize fold s xs = f at hh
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

/-! What Hole 2 gives, with no more proof. -/

/-- From the stamped events in any order. -/
theorem khana_any_order (s : Schema) (ops : List Op) {ys : List (Nat × Op)} (h : (stamped ops).Perm ys)
    (e : EId) (a : Attr) (v : Val) :
    holds s (lwwS.run ys) e a v ↔ fold s ops e a v = true := by
  rw [← lwwS.run_perm lwwS_comm h]; exact (lww_correct s ops).2 e a v

/-- From chunks, each folded alone, grouped and ordered any way, joined. -/
theorem khana_chunks (s : Schema) (ops : List Op) (chunks : List (List (Nat × Op)))
    (h : (stamped ops).Perm chunks.flatten) (e : EId) (a : Attr) (v : Val) :
    holds s (chunks.map lwwS.run).prod e a v ↔ fold s ops e a v = true := by
  rw [← lwwS.run_flatten]; exact khana_any_order s ops h e a v

/-- Newest first. -/
theorem khana_backfill (s : Schema) (ops : List Op) (e : EId) (a : Attr) (v : Val) :
    holds s (lwwS.run (stamped ops).reverse) e a v ↔ fold s ops e a v = true :=
  khana_any_order s ops (List.reverse_perm _).symm e a v

/-- Two halves folded side by side, then joined. -/
theorem khana_halves (s : Schema) (ops : List Op) {xs ys : List (Nat × Op)} (h : (stamped ops).Perm (xs ++ ys))
    (e : EId) (a : Attr) (v : Val) :
    holds s (lwwS.run xs * lwwS.run ys) e a v ↔ fold s ops e a v = true := by
  rw [← Summary.run_append]; exact khana_any_order s ops h e a v

end Spec.Hole
