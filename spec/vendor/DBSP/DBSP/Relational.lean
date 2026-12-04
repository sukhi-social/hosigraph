-- Copyright 2022-2023 VMware, Inc.
-- SPDX-License-Identifier: BSD-2-Clause
-- Ported from Lean 3 (src/relational.lean) to Lean 4.
import DBSP.ZSet
import DBSP.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relational operators on Z-sets

Each relational operator is defined on Z-sets, shown to agree with its set version on sets (`*_ok`), and
shown to preserve positivity.  `distinct` commutes with or can be dropped around most of them, which is
what makes the incremental versions cheap.
-/

namespace DBSP

open ZSet

variable {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem distinct_is_set (m : Z[A]) : is_set (distinct m) := by
  intro a ha
  rw [elem_mp, distinct_apply] at ha
  rw [distinct_apply]
  split_ifs at ha ⊢ <;> simp_all

theorem distinct_is_bag (m : Z[A]) : is_bag (distinct m) := set_is_bag _ (distinct_is_set m)

theorem distinct_set_id (m : Z[A]) : is_set m → distinct m = m := by
  intro h
  ext a
  rw [distinct_apply]
  rcases (is_set_or m).mp h a with hma | hma <;> rw [hma] <;> norm_num

@[simp] theorem distinct_set_simp (m : Z[A]) : is_set (distinct m) ↔ True := iff_true_intro (distinct_is_set m)

@[simp] theorem distinct_bag_simp (m : Z[A]) : is_bag (distinct m) ↔ True := iff_true_intro (distinct_is_bag m)

theorem bag_nonneg {m : Z[A]} (h : is_bag m) (a : A) : 0 ≤ m a := (zset_le_ext 0 m).mp h a

theorem distinct_elem {m : Z[A]} {a : A} : is_bag m → (a ∈ distinct m ↔ a ∈ m) := by
  intro hpos
  rw [elem_mp, elem_mp, distinct_apply]
  have h := bag_nonneg hpos a
  split_ifs with h' <;> simp <;> omega

theorem distinct_pos : fun_positive (@distinct A _) := fun m _ => distinct_is_bag m

@[simp] theorem distinct_0 : distinct (0 : Z[A]) = 0 := by ext a; simp

/-- A query is an operator on streams of Z-sets. -/
abbrev query (A B : Type) [DecidableEq A] [DecidableEq B] := operator Z[A] Z[B]

/-- Set union: deduplicated sum. -/
def union (m1 m2 : Z[A]) : Z[A] := distinct (m1 + m2)

instance : Union Z[A] := ⟨union⟩

theorem union_eq (m1 m2 : Z[A]) : m1 ∪ m2 = union m1 m2 := rfl

theorem union_apply (m1 m2 : Z[A]) (a : A) : union m1 m2 a = if 0 < m1 a + m2 a then 1 else 0 := by
  simp [union]

theorem union_ok (s1 s2 : Finset A) :
    ZSet.to_set (ZSet.from_set s1 ∪ ZSet.from_set s2) = s1 ∪ s2 := by
  ext a
  rw [elem_to_set, union_eq, elem_mp, union_apply, Finset.mem_union]
  simp only [from_set_apply]
  split_ifs <;> simp_all

theorem union_pos : fun_positive2 (@union A _) := fun m1 m2 _ _ => distinct_is_bag _

theorem map_ok (f : A → B) (s : Finset A) : (ZSet.map f (ZSet.from_set s)).support = s.image f := by
  ext b
  rw [DFinsupp.mem_support_iff, map_is_card, Finset.mem_image]
  simp only [ne_eq, Nat.cast_eq_zero, Multiset.count_eq_zero, not_not, Multiset.mem_map, Finset.mem_val]

theorem map_pos (f : A → B) : fun_positive (ZSet.map f) := by
  intro m h
  unfold is_bag
  rw [zset_le_ext]
  intro b
  unfold ZSet.map
  rw [flatmap_apply]
  exact map_at_nonneg f m b h

section filter

variable (p : A → Prop) [DecidablePred p]

/-- Keep the rows satisfying `p`. -/
def filter (m : Z[A]) : Z[A] := DFinsupp.mk (m.support.filter p) (fun a => m a)

@[simp] theorem filter_apply (m : Z[A]) (a : A) : filter p m a = if p a then m a else 0 := by
  simp only [filter, DFinsupp.mk_apply, Finset.mem_filter, DFinsupp.mem_support_iff]
  by_cases hp : p a
  · by_cases hm : m a = 0 <;> simp [hp, hm]
  · simp [hp]

theorem filter_support (m : Z[A]) : (filter p m).support = m.support.filter p := by
  ext a
  simp only [DFinsupp.mem_support_iff, filter_apply, Finset.mem_filter]
  split_ifs with h <;> simp [h]

theorem filter_ok (s : Finset A) : ZSet.to_set (filter p (ZSet.from_set s)) = s.filter p := by
  ext a
  rw [elem_to_set, elem_mp, filter_apply, Finset.mem_filter]
  simp only [from_set_apply]
  split_ifs <;> simp_all

theorem filter_linear (m1 m2 : Z[A]) : filter p (m1 + m2) = filter p m1 + filter p m2 := by
  ext a
  simp only [filter_apply, ZSet.add_apply]
  split_ifs <;> simp

theorem filter_pos : fun_positive (filter p) := by
  intro m h
  unfold is_bag
  rw [zset_le_ext]
  intro a
  simp only [filter_apply]
  split_ifs
  · exact bag_nonneg h a
  · exact le_rfl

theorem filter_0 : filter p (0 : Z[A]) = 0 := by ext a; simp

end filter

section product

/-- Cartesian product, multiplying multiplicities. -/
def product (m1 : Z[A]) (m2 : Z[B]) : Z[A × B] :=
  DFinsupp.mk (m1.support ×ˢ m2.support) (fun ab => m1 ab.1.1 * m2 ab.1.2)

@[simp] theorem product_apply (m1 : Z[A]) (m2 : Z[B]) (ab : A × B) :
    product m1 m2 ab = m1 ab.1 * m2 ab.2 := by
  simp only [product, DFinsupp.mk_apply, Finset.mem_product, DFinsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · rcases not_and_or.mp h with h | h <;> simp_all

theorem product_ok (s1 : Finset A) (s2 : Finset B) :
    ZSet.to_set (product (ZSet.from_set s1) (ZSet.from_set s2)) = s1 ×ˢ s2 := by
  ext ⟨a, b⟩
  rw [elem_to_set, elem_mp, product_apply, Finset.mem_product]
  simp only [from_set_apply]
  split_ifs <;> simp_all

theorem product_bilinear : bilinear (@product A B _ _) := by
  constructor
  · intro x1 x2 y; ext ab; simp [add_mul]
  · intro x y1 y2; ext ab; simp [mul_add]

theorem product_pos : fun_positive2 (@product A B _ _) := by
  intro m1 m2 h1 h2
  unfold is_bag
  rw [zset_le_ext]
  intro ab
  rw [product_apply]
  exact mul_nonneg (bag_nonneg h1 _) (bag_nonneg h2 _)

@[simp] theorem product_0 : @product A B _ _ 0 0 = 0 := by ext ab; simp

section equi_join

variable (π1 : A → C) (π2 : B → C)

/-- The rows of the product whose keys agree. -/
def equi_join (m1 : Z[A]) (m2 : Z[B]) : Z[A × B] := filter (fun t => π1 t.1 = π2 t.2) (product m1 m2)

@[simp] theorem equi_join_apply (m1 : Z[A]) (m2 : Z[B]) (t : A × B) :
    equi_join π1 π2 m1 m2 t = if π1 t.1 = π2 t.2 then m1 t.1 * m2 t.2 else 0 := by
  simp [equi_join]

theorem equi_join_bilinear : bilinear (equi_join π1 π2) := by
  constructor
  · intro x1 x2 y; unfold equi_join; rw [product_bilinear.1, filter_linear]
  · intro x y1 y2; unfold equi_join; rw [product_bilinear.2, filter_linear]

theorem equi_join_pos : fun_positive2 (equi_join π1 π2) :=
  fun m1 m2 h1 h2 => filter_pos _ _ (product_pos m1 m2 h1 h2)

@[simp] theorem equi_join_0_l (b : Z[B]) : equi_join π1 π2 0 b = 0 := by ext t; simp

@[simp] theorem equi_join_0_r (a : Z[A]) : equi_join π1 π2 a 0 = 0 := by ext t; simp

end equi_join

end product

/-- Intersection, multiplying multiplicities. -/
def intersect (m1 m2 : Z[A]) : Z[A] := DFinsupp.mk (m1.support ∩ m2.support) (fun a => m1 a * m2 a)

instance : Inter Z[A] := ⟨intersect⟩

@[simp] theorem intersect_apply (m1 m2 : Z[A]) (a : A) : (m1 ∩ m2) a = m1 a * m2 a := by
  show intersect m1 m2 a = _
  simp only [intersect, DFinsupp.mk_apply, Finset.mem_inter, DFinsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · rcases not_and_or.mp h with h | h <;> simp_all

@[simp] theorem intersect_0 : (0 : Z[A]) ∩ 0 = 0 := by ext a; simp

@[simp] theorem intersect_support (m1 m2 : Z[A]) : (m1 ∩ m2).support = m1.support ∩ m2.support := by
  ext a; simp [DFinsupp.mem_support_iff, not_or]

theorem intersect_ok (s1 s2 : Finset A) :
    ZSet.to_set (ZSet.from_set s1 ∩ ZSet.from_set s2) = s1 ∩ s2 := by
  ext a
  rw [elem_to_set, elem_mp, intersect_apply, Finset.mem_inter]
  simp only [from_set_apply]
  split_ifs <;> simp_all

theorem intersect_pos : fun_positive2 ((· ∩ ·) : Z[A] → Z[A] → Z[A]) := by
  intro m1 m2 h1 h2
  unfold is_bag
  rw [zset_le_ext]
  intro a
  simp only [intersect_apply]
  exact mul_nonneg (bag_nonneg h1 a) (bag_nonneg h2 a)

theorem intersect_bilinear : bilinear ((· ∩ ·) : Z[A] → Z[A] → Z[A]) := by
  constructor
  · intro x1 x2 y; ext a; simp [add_mul]
  · intro x y1 y2; ext a; simp [mul_add]

/-- Set difference: deduplicated subtraction. -/
def difference (m1 m2 : Z[A]) : Z[A] := distinct (m1 - m2)

theorem difference_ok (s1 s2 : Finset A) :
    ZSet.to_set (difference (ZSet.from_set s1) (ZSet.from_set s2)) = s1 \ s2 := by
  ext a
  rw [elem_to_set, elem_mp, difference, distinct_apply, Finset.mem_sdiff]
  simp only [ZSet.sub_apply, from_set_apply]
  split_ifs <;> simp_all

section group_by

variable {K : Type} [DecidableEq K] (p : A → K)

/-- Partition a Z-set by the key `p`. -/
def group_by (m : Z[A]) : Π₀ _ : K, Z[A] :=
  DFinsupp.mk (m.support.image p)
    (fun k => DFinsupp.mk (m.support.filter (fun a => p a = k.1)) (fun a => if p a.1 = k.1 then m a.1 else 0))

@[simp] theorem group_by_apply (m : Z[A]) (k : K) (a : A) :
    group_by p m k a = if p a = k then m a else 0 := by
  unfold group_by
  rw [DFinsupp.mk_apply]
  by_cases hk : k ∈ m.support.image p
  · rw [dif_pos hk, DFinsupp.mk_apply]
    by_cases hpa : p a = k <;> by_cases hma : m a = 0 <;> simp [hpa, hma, DFinsupp.mem_support_iff]
  · rw [dif_neg hk]
    by_cases hpa : p a = k
    · have hma : m a = 0 := by
        by_contra hne
        exact hk (Finset.mem_image.mpr ⟨a, DFinsupp.mem_support_iff.mpr hne, hpa⟩)
      simp [hpa, hma]
    · simp [hpa]

theorem group_by_support (m : Z[A]) (k : K) :
    (group_by p m k).support = m.support.filter (fun a => p a = k) := by
  ext a
  simp only [DFinsupp.mem_support_iff, group_by_apply, Finset.mem_filter]
  split_ifs with h <;> simp [h]

theorem elem_group_by (m : Z[A]) (k : K) (a : A) : a ∈ group_by p m k ↔ p a = k ∧ a ∈ m := by
  rw [elem_mp, elem_mp, group_by_apply]
  split_ifs with h <;> simp [h]

theorem group_by_linear (m1 m2 : Z[A]) : group_by p (m1 + m2) = group_by p m1 + group_by p m2 := by
  ext k a
  simp only [group_by_apply, DFinsupp.add_apply, ZSet.add_apply]
  split_ifs <;> simp

end group_by

/-! A few properties about `distinct`. -/

theorem filter_distinct_comm (p : A → Prop) [DecidablePred p] (i : Z[A]) :
    filter p (distinct i) = distinct (filter p i) := by
  ext a
  simp only [filter_apply, distinct_apply]
  split_ifs <;> simp_all

theorem product_distinct_comm (i1 : Z[A]) (i2 : Z[B]) :
    is_bag i1 → is_bag i2 → product (distinct i1) (distinct i2) = distinct (product i1 i2) := by
  intro hpos1 hpos2
  ext ⟨a, b⟩
  have h1 := bag_nonneg hpos1 a
  have h2 := bag_nonneg hpos2 b
  simp only [product_apply, distinct_apply]
  by_cases ha : i1 a > 0 <;> by_cases hb : i2 b > 0
  · rw [if_pos ha, if_pos hb, if_pos (mul_pos ha hb)]; rfl
  · rw [if_pos ha, if_neg hb, if_neg (by nlinarith)]; rfl
  · rw [if_neg ha, if_pos hb, if_neg (by nlinarith)]; rfl
  · rw [if_neg ha, if_neg hb, if_neg (by nlinarith)]; rfl

theorem join_distinct_comm (π1 : A → C) (π2 : B → C) (i1 : Z[A]) (i2 : Z[B]) :
    is_bag i1 → is_bag i2 →
      equi_join π1 π2 (distinct i1) (distinct i2) = distinct (equi_join π1 π2 i1 i2) := by
  intro hpos1 hpos2
  unfold equi_join
  rw [← filter_distinct_comm, product_distinct_comm _ _ hpos1 hpos2]

theorem intersect_distinct_comm (i1 i2 : Z[A]) :
    is_bag i1 → is_bag i2 → distinct i1 ∩ distinct i2 = distinct (i1 ∩ i2) := by
  intro hpos1 hpos2
  ext a
  have h1 := bag_nonneg hpos1 a
  have h2 := bag_nonneg hpos2 a
  simp only [intersect_apply, distinct_apply]
  by_cases ha : i1 a > 0 <;> by_cases hb : i2 a > 0
  · rw [if_pos ha, if_pos hb, if_pos (mul_pos ha hb)]; rfl
  · rw [if_pos ha, if_neg hb, if_neg (by nlinarith)]; rfl
  · rw [if_neg ha, if_pos hb, if_neg (by nlinarith)]; rfl
  · rw [if_neg ha, if_neg hb, if_neg (by nlinarith)]; rfl

private theorem map_at_distinct_none (f : A → B) (i : Z[A]) (b : B) :
    (∀ a, a ∈ i → f a ≠ b) → flatmap_at (fun a => ({f a} : Z[B])) (distinct i) b = 0 := by
  intro h
  rw [flatmap_map_at]
  apply Finset.sum_eq_zero
  intro x hx
  have hxi : x ∈ i := by
    rw [DFinsupp.mem_support_iff, distinct_apply] at hx
    rw [elem_mp]
    split_ifs at hx with hpos
    · exact ne_of_gt hpos
    · exact absurd rfl hx
  rw [if_neg (h x hxi)]

theorem map_inj_distinct_comm (f : A → B) (f_inj : Function.Injective f) (i : Z[A]) :
    is_bag i → distinct (ZSet.map f i) = ZSet.map f (distinct i) := by
  intro hpos
  ext b
  rw [distinct_apply]
  unfold ZSet.map
  rw [flatmap_apply, flatmap_apply]
  split_ifs with h
  · rw [gt_iff_lt, map_at_pos _ _ _ hpos] at h
    obtain ⟨a, hel, hf⟩ := h
    have hia : 0 < i a := lt_of_le_of_ne (bag_nonneg hpos a) (Ne.symm ((elem_mp i a).mp hel))
    rw [flatmap_map_at]
    have hmem : a ∈ (distinct i).support := by
      rw [DFinsupp.mem_support_iff, distinct_apply, if_pos hia]; exact one_ne_zero
    rw [← Finset.sum_erase_add _ _ hmem, Finset.sum_eq_zero]
    · rw [if_pos hf, distinct_apply, if_pos hia, zero_add]
    · intro x hx
      rw [Finset.mem_erase] at hx
      split_ifs with hfx
      · exact absurd (f_inj (hfx.trans hf.symm)) hx.1
      · rfl
  · push_neg at h
    rw [map_at_distinct_none]
    intro a ha hfa
    have hia : 0 < i a := lt_of_le_of_ne (bag_nonneg hpos a) (Ne.symm ((elem_mp i a).mp ha))
    have : 0 < flatmap_at (fun a => ({f a} : Z[B])) i b := (map_at_pos f i b hpos).mpr ⟨a, ha, hfa⟩
    exact absurd h (not_le.mpr this)

@[simp] theorem distinct_idem (i : Z[A]) : distinct (distinct i) = distinct i := by
  ext a
  simp only [distinct_apply]
  split_ifs <;> simp_all

theorem filter_distinct_dedup (p : A → Prop) [DecidablePred p] (i : Z[A]) :
    distinct (filter p (distinct i)) = distinct (filter p i) := by
  rw [filter_distinct_comm, distinct_idem]

theorem map_distinct_dedup (f : A → B) (i : Z[A]) :
    is_bag i → distinct (ZSet.map f (distinct i)) = distinct (ZSet.map f i) := by
  intro hpos
  ext b
  simp only [distinct_apply]
  unfold ZSet.map
  rw [flatmap_apply, flatmap_apply]
  have e : 0 < flatmap_at (fun a => ({f a} : Z[B])) (distinct i) b ↔
      0 < flatmap_at (fun a => ({f a} : Z[B])) i b := by
    rw [map_at_pos _ _ _ (distinct_is_bag i), map_at_pos _ _ _ hpos]
    simp only [distinct_elem hpos]
  simp only [gt_iff_lt, e]

theorem add_distinct_dedup (i1 i2 : Z[A]) :
    is_bag i1 → is_bag i2 → distinct (distinct i1 + distinct i2) = distinct (i1 + i2) := by
  intro hpos1 hpos2
  ext a
  have h1 := bag_nonneg hpos1 a
  have h2 := bag_nonneg hpos2 a
  simp only [distinct_apply, ZSet.add_apply]
  split_ifs <;> omega

theorem product_distinct_dedup (i1 : Z[A]) (i2 : Z[B]) :
    is_bag i1 → is_bag i2 → distinct (product (distinct i1) (distinct i2)) = distinct (product i1 i2) := by
  intro hpos1 hpos2
  rw [product_distinct_comm _ _ hpos1 hpos2, distinct_idem]

theorem join_distinct_dedup (π1 : A → C) (π2 : B → C) (i1 : Z[A]) (i2 : Z[B]) :
    is_bag i1 → is_bag i2 →
      distinct (equi_join π1 π2 (distinct i1) (distinct i2)) = distinct (equi_join π1 π2 i1 i2) := by
  intro hpos1 hpos2
  rw [join_distinct_comm _ _ _ _ hpos1 hpos2, distinct_idem]

theorem intersect_distinct_dedup (i1 i2 : Z[A]) :
    is_bag i1 → is_bag i2 → distinct (distinct i1 ∩ distinct i2) = distinct (i1 ∩ i2) := by
  intro hpos1 hpos2
  rw [intersect_distinct_comm _ _ hpos1 hpos2, distinct_idem]

end DBSP
