-- Copyright 2022-2023 VMware, Inc.
-- SPDX-License-Identifier: BSD-2-Clause
-- Ported from Lean 3 (src/zset.lean) to Lean 4.  The printing helpers (`graph`, `to_format`) are left
-- out; the order is Mathlib's pointwise order on `Π₀`.
import Mathlib.Data.DFinsupp.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Multiset.Filter
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int

/-!
# Z-sets

`Z[A]` is a collection of rows of type `A` with *integer multiplicities*: multiplicities above 1 are
duplicates, and negative ones are retractions.  It is modelled as a finitely supported function `A → ℤ`, so
it is the free abelian group over `A`, and it can represent both a table and a change to a table.
-/

namespace DBSP

variable {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- A Z-set: a function `A → ℤ` with finite support. -/
abbrev ZSet (A : Type) := Π₀ _ : A, ℤ

notation "Z[" T "]" => ZSet T

namespace ZSet

@[simp] theorem add_apply (m1 m2 : Z[A]) (a : A) : (m1 + m2) a = m1 a + m2 a := rfl

@[simp] theorem sub_apply (m1 m2 : Z[A]) (a : A) : (m1 - m2) a = m1 a - m2 a := rfl

@[simp] theorem neg_apply (m : Z[A]) (a : A) : (-m) a = -(m a) := rfl

theorem add_support (m1 m2 : Z[A]) :
    (m1 + m2).support = (m1.support ∪ m2.support).filter (fun a => m1 a + m2 a ≠ 0) := by
  ext a
  simp only [DFinsupp.mem_support_iff, add_apply, Finset.mem_filter, Finset.mem_union]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hc
    push Not at hc
    exact h (by rw [hc.1, hc.2]; rfl)
  · exact fun h => h.2

instance : EmptyCollection Z[A] := ⟨0⟩

/-- The Z-set holding `a` once. -/
protected def single (a : A) : Z[A] := DFinsupp.single a 1

instance : Singleton A Z[A] := ⟨ZSet.single⟩

instance : Insert A Z[A] := ⟨fun a m => m + {a}⟩

@[simp] theorem emptyc_apply (a : A) : (∅ : Z[A]) a = 0 := rfl

@[simp] theorem single_apply (a a' : A) : ({a} : Z[A]) a' = if a = a' then 1 else 0 := by
  show DFinsupp.single a 1 a' = _
  by_cases h : a = a'
  · subst h; simp
  · simp [DFinsupp.single_apply, h]

@[simp] theorem insert_apply (a : A) (m : Z[A]) (a' : A) :
    (insert a m : Z[A]) a' = m a' + if a = a' then 1 else 0 := by
  show (m + {a}) a' = _
  simp

instance : LawfulSingleton A Z[A] := ⟨fun x => by ext a; simp⟩

theorem zset_le_ext (m1 m2 : Z[A]) : m1 ≤ m2 ↔ ∀ a, m1 a ≤ m2 a := DFinsupp.le_def

instance : Membership A Z[A] := ⟨fun m a => a ∈ m.support⟩

theorem elem_eq (a : A) (m : Z[A]) : (a ∈ m) = (a ∈ m.support) := rfl

instance (a : A) (m : Z[A]) : Decidable (a ∈ m) := inferInstanceAs (Decidable (a ∈ m.support))

/-- The Z-set of a finite set: every member with multiplicity 1. -/
protected def from_set (s : Finset A) : Z[A] := DFinsupp.mk s (fun _ => 1)

@[simp] theorem from_set_apply (s : Finset A) (a : A) : ZSet.from_set s a = if a ∈ s then 1 else 0 := by
  simp [ZSet.from_set, DFinsupp.mk_apply]

@[simp] theorem from_set_support (s : Finset A) : (ZSet.from_set s).support = s := by
  ext a; simp [DFinsupp.mem_support_iff]

/-- The elements with non-zero multiplicity. -/
protected def to_set (s : Z[A]) : Finset A := s.support

@[simp] theorem elem_to_set (a : A) (m : Z[A]) : a ∈ ZSet.to_set m ↔ a ∈ m := Iff.rfl

@[simp] theorem elem_from_set (a : A) (s : Finset A) : a ∈ ZSet.from_set s ↔ a ∈ s := by
  rw [elem_eq]; simp

theorem to_from_set (s : Finset A) : ZSet.to_set (ZSet.from_set s) = s := by
  ext a; simp

/-! The paper's positivity notions: `is_bag` for Z-sets, `fun_positive` for functions. -/

/-- Every element present has multiplicity exactly 1. -/
def is_set (m : Z[A]) : Prop := ∀ a, a ∈ m → m a = 1

/-- No negative multiplicities. -/
def is_bag (m : Z[A]) : Prop := 0 ≤ m

def fun_positive (f : Z[A] → Z[B]) : Prop := ∀ m, is_bag m → is_bag (f m)

def fun_positive2 (f : Z[A] → Z[B] → Z[C]) : Prop := ∀ m1 m2, is_bag m1 → is_bag m2 → is_bag (f m1 m2)

theorem elem_mp (m : Z[A]) (a : A) : a ∈ m ↔ m a ≠ 0 := by
  rw [elem_eq]; exact DFinsupp.mem_support_iff

theorem not_elem_mp (a : A) (m : Z[A]) : a ∉ m ↔ m a = 0 := by
  rw [elem_mp]; exact not_not

theorem is_set_or (s : Z[A]) : is_set s ↔ ∀ a, s a = 0 ∨ s a = 1 := by
  unfold is_set
  constructor
  · intro h a
    by_cases ha : a ∈ s
    · exact Or.inr (h a ha)
    · exact Or.inl ((not_elem_mp a s).mp ha)
  · intro h a ha
    rcases h a with h0 | h1
    · exact absurd h0 ((elem_mp s a).mp ha)
    · exact h1

@[simp] theorem is_set_0 : is_set (0 : Z[A]) := by
  rw [is_set_or]; intro a; exact Or.inl rfl

theorem set_is_bag (s : Z[A]) : is_set s → is_bag s := by
  intro hset
  unfold is_bag
  rw [zset_le_ext]
  intro a
  rcases (is_set_or s).mp hset a with h | h <;> simp [h]

@[simp] theorem elem_single (a x : A) : x ∈ ({a} : Z[A]) ↔ a = x := by
  rw [elem_mp]; simp

@[simp] theorem support_single (a : A) : DFinsupp.support ({a} : Z[A]) = {a} := by
  ext x; simp [DFinsupp.mem_support_iff, eq_comm]

/-- Deduplication: multiplicity 1 for every element with positive multiplicity. -/
def distinct (m : Z[A]) : Z[A] := DFinsupp.mk (m.support.filter (fun a => m a > 0)) (fun _ => 1)

@[simp] theorem distinct_apply (m : Z[A]) (a : A) : distinct m a = if m a > 0 then 1 else 0 := by
  simp only [distinct, DFinsupp.mk_apply, Finset.mem_filter, DFinsupp.mem_support_iff]
  by_cases h : m a > 0
  · simp [h, ne_of_gt h]
  · simp [h]

section sum_linear

theorem sum_union_zero_l {α : Type} [AddCommMonoid α] (f : A → α) (s s' : Finset A) :
    (∀ x, x ∈ s' → x ∉ s → f x = 0) → (s ∪ s').sum f = s.sum f := by
  intro hz
  symm
  apply Finset.sum_subset Finset.subset_union_left
  intro x hx hxs
  rcases Finset.mem_union.mp hx with h | h
  · exact absurd h hxs
  · exact hz x h hxs

variable {G : Type} [AddCommGroup G] (f : A → ℤ → G)

theorem general_sum_linear (m1 m2 : Z[A]) :
    (∀ a, f a 0 = 0) →
    (∀ a m1 m2, f a (m1 + m2) = f a m1 + f a m2) →
    (m1 + m2).support.sum (fun a => f a ((m1 + m2) a)) =
      m1.support.sum (fun a => f a (m1 a)) + m2.support.sum (fun a => f a (m2 a)) := by
  intro hf0 hflin
  have key : ∀ (m : Z[A]) (s : Finset A), m.support ⊆ s →
      s.sum (fun a => f a (m a)) = m.support.sum (fun a => f a (m a)) := by
    intro m s hsub
    symm
    apply Finset.sum_subset hsub
    intro x _ hx
    rw [DFinsupp.mem_support_iff, not_not] at hx
    rw [hx, hf0]
  rw [← key (m1 + m2) (m1.support ∪ m2.support) DFinsupp.support_add,
    ← key m1 (m1.support ∪ m2.support) Finset.subset_union_left,
    ← key m2 (m1.support ∪ m2.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [add_apply, hflin]

end sum_linear

/-! `flatmap` and `map`, with the properties used to reason about them as relational operators. -/

section flatmap

variable (f : A → Z[B])

/-- The core of `flatmap`, as a plain function. -/
def flatmap_at (m : Z[A]) : B → ℤ := fun b => m.support.sum (fun a => f a b * m a)

def flatmap (m : Z[A]) : Z[B] :=
  DFinsupp.mk (m.support.biUnion (fun a => (f a).support)) (fun b => flatmap_at f m b)

/-- The support chosen for `flatmap` is an over-approximation, so `flatmap` is `flatmap_at`. -/
theorem flatmap_apply (m : Z[A]) (b : B) : flatmap f m b = flatmap_at f m b := by
  simp only [flatmap, DFinsupp.mk_apply]
  split_ifs with h
  · rfl
  · symm
    apply Finset.sum_eq_zero
    intro x hx
    have : f x b = 0 := by
      by_contra hne
      exact h (Finset.mem_biUnion.mpr ⟨x, hx, DFinsupp.mem_support_iff.mpr hne⟩)
    rw [this, zero_mul]

theorem flatmap_0 : flatmap f 0 = 0 := by
  ext b; rw [flatmap_apply]; simp [flatmap_at]

theorem flatmap_linear (m1 m2 : Z[A]) : flatmap f (m1 + m2) = flatmap f m1 + flatmap f m2 := by
  ext b
  rw [add_apply, flatmap_apply, flatmap_apply, flatmap_apply]
  unfold flatmap_at
  exact general_sum_linear (fun a m => f a b * m) m1 m2 (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

theorem flatmap_from_set_card (s : Finset A) (b : B) :
    (∀ a, is_set (f a)) →
    flatmap_at f (ZSet.from_set s) b = (s.filter (fun x => b ∈ f x)).card := by
  intro hset
  unfold flatmap_at
  rw [from_set_support, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro x hx
  rw [from_set_apply, if_pos hx, mul_one]
  by_cases h : b ∈ f x
  · simp [h, hset x b h]
  · simp [h, (not_elem_mp b (f x)).mp h]

theorem map_from_set_card (g : A → B) (s : Finset A) (b : B) :
    flatmap_at (fun a => ({g a} : Z[B])) (ZSet.from_set s) b = (s.filter (fun x => g x = b)).card := by
  rw [flatmap_from_set_card]
  · simp
  · intro a x hx
    rw [elem_single] at hx
    simp [hx]

end flatmap

section map

variable (f : A → B)

/-- Apply `f` to every element, adding the multiplicities of elements that collide. -/
protected def map (m : Z[A]) : Z[B] := flatmap (fun a => {f a}) m

theorem flatmap_map_at (m : Z[A]) (b : B) :
    flatmap_at (fun a => ({f a} : Z[B])) m b = m.support.sum (fun a => if f a = b then m a else 0) := by
  unfold flatmap_at
  apply Finset.sum_congr rfl
  intro a _
  simp

theorem map_apply (m : Z[A]) (b : B) :
    ZSet.map f m b = m.support.sum (fun a => if f a = b then m a else 0) := by
  unfold ZSet.map; rw [flatmap_apply, flatmap_map_at]

theorem map_linear (m1 m2 : Z[A]) : ZSet.map f (m1 + m2) = ZSet.map f m1 + ZSet.map f m2 :=
  flatmap_linear _ m1 m2

theorem map_is_card (s : Finset A) (b : B) : ZSet.map f (ZSet.from_set s) b = (s.val.map f).count b := by
  unfold ZSet.map
  rw [flatmap_apply, map_from_set_card, Multiset.count, Multiset.countP_map, Finset.card_def]
  simp only [Finset.filter_val]
  rw [Multiset.filter_congr (p := fun x => f x = b) (q := fun a => b = f a) (fun x _ => eq_comm)]

theorem map_at_nonneg (m : Z[A]) (b : B) : is_bag m → 0 ≤ flatmap_at (fun a => ({f a} : Z[B])) m b := by
  intro hpos
  rw [flatmap_map_at]
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact (zset_le_ext 0 m).mp hpos x
  · exact le_rfl

theorem map_at_pos (m : Z[A]) (b : B) :
    is_bag m → (0 < flatmap_at (fun a => ({f a} : Z[B])) m b ↔ ∃ a, a ∈ m ∧ f a = b) := by
  intro hpos
  have hnn : ∀ x, 0 ≤ m x := (zset_le_ext 0 m).mp hpos
  rw [flatmap_map_at]
  constructor
  · intro hmap
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero] at hmap
    · exact lt_irrefl _ hmap
    · intro x hx
      split_ifs with hfx
      · exact absurd hfx (h x hx)
      · rfl
  · rintro ⟨a, hel, hf⟩
    apply Finset.sum_pos'
    · intro x _
      split_ifs
      · exact hnn x
      · exact le_rfl
    · refine ⟨a, hel, ?_⟩
      rw [if_pos hf]
      exact lt_of_le_of_ne (hnn a) (Ne.symm ((elem_mp m a).mp hel))

end map

end ZSet

end DBSP
