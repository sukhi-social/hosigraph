/-
# Erasure: an event, and a mask at read time

An erasure is logged like any event (P1: nothing shrinks).  The erased ids are a view of their own, a commutative
summary under union (`erasedS`), so the set only grows (`erased_grows`).

The khana does not change on an erasure.  It is keyed by entity, so masking is exact at read time: a query asks
the erased set, then the khana (`query`), and that says what Spec's fold says of the log with every operation of an
erased entity taken out (`query_correct`).  Rewriting the files to drop erased records is then a matter for the
files: it changes no answer (`cleanup_invisible`).
-/
import Hosigraph.Impl.Khana

namespace Impl
open Spec Core

/-- A set of ids, under union. -/
def Ids := EId → Bool

instance : CommMonoid Ids where
  mul a b := fun e => a e || b e
  one := fun _ => false
  mul_assoc a b c := funext fun e => Bool.or_assoc (a e) (b e) (c e)
  one_mul a := funext fun e => Bool.false_or (a e)
  mul_one a := funext fun e => Bool.or_false (a e)
  mul_comm a b := funext fun e => Bool.or_comm (a e) (b e)

def erasedS : Summary Rec := ⟨Ids, fun | (_, .op _) => 1 | (_, .erase x) => fun e => e == x⟩

theorem erasedS_comm : erasedS.Comm := fun (a b : Ids) => mul_comm a b

theorem erased_grows (h z : List Rec) (x : EId) (hx : erasedS.run h x = true) :
    erasedS.run (h ++ z) x = true := by
  rw [Summary.run_append]
  show (erasedS.run h x || erasedS.run z x) = true
  simp [hx]

/-- The operations not masked by `X`. -/
def visible (X : Ids) (rs : List (Nat × Op)) : List (Nat × Op) := rs.filter fun r => !X (eidOf r.2)

/-- Masking does not change the khana at an entity that is not masked. -/
theorem lww_mask (X : Ids) (rs : List (Nat × Op)) {e : EId} (hx : X e = false) (a : Attr) (v : Val) :
    lwwS.run (visible X rs) e a v = lwwS.run rs e a v := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨n, o⟩ := r
    by_cases hk : X (eidOf o) = true
    · have hne : eidOf o ≠ e := fun h => by simp [h, hx] at hk
      rw [visible, List.filter_cons_of_neg (by simp [hk]), ← visible, ih, Summary.run_cons]
      show _ = (max (cellOf (n, o) e a v).1 _, max (cellOf (n, o) e a v).2 _)
      rw [cellOf_other n o e a v hne]; simp
    · rw [visible, List.filter_cons_of_pos (by simp [hk]), ← visible, Summary.run_cons, Summary.run_cons]
      show (max _ (lwwS.run (visible X rs) e a v).1, max _ (lwwS.run (visible X rs) e a v).2) =
        (max _ (lwwS.run rs e a v).1, max _ (lwwS.run rs e a v).2)
      rw [ih]

/-- An entity with no operations has empty cells. -/
theorem lww_untouched (rs : List (Nat × Op)) {e : EId} (h : ∀ r ∈ rs, eidOf r.2 ≠ e) (a : Attr) (v : Val) :
    lwwS.run rs e a v = (0, 0) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨n, o⟩ := r
    rw [Summary.run_cons]
    show (max (cellOf (n, o) e a v).1 (lwwS.run rs e a v).1, max (cellOf (n, o) e a v).2 (lwwS.run rs e a v).2) = _
    rw [cellOf_other n o e a v (h (n, o) (by simp)), ih fun r hr => h r (by simp [hr])]; rfl

/-- A query: the erased set first, then the khana. -/
def query (s : Schema) (khana : Lww) (erased : Ids) (e : EId) (a : Attr) (v : Val) : Prop :=
  erased e = false ∧ holds s khana e a v

theorem query_correct (s : Schema) (rs : List Rec) (B : Nat) (h : Seqs rs B) (hB : 1 ≤ B)
    (e : EId) (a : Attr) (v : Val) :
    query s (khanaS.run rs) (erasedS.run rs) e a v ↔
      fold s ((visible (erasedS.run rs) (opsOf rs)).map Prod.snd) e a v = true := by
  set X := erasedS.run rs
  have hv : Seqs (visible X (opsOf rs)) B := h.opsOf.sublist List.filter_sublist
  rw [← (lww_correct s _ B hv hB).2]
  unfold query
  rw [khanaS_run]
  cases hx : X e with
  | false =>
    simp only [true_and]
    exact holds_congr (congrArg Prod.fst (lww_mask X (opsOf rs) hx a v)).symm
      (fun w => (congrArg Prod.snd (lww_mask X (opsOf rs) hx a w)).symm)
  | true =>
    simp only [Bool.true_eq_false, false_and, false_iff]
    rintro ⟨hodd, -⟩
    rw [lww_untouched _ (fun r hr => fun he => by
      simp only [visible, List.mem_filter] at hr; simp [he, hx] at hr)] at hodd
    simp at hodd

/-- Dropping the erased entities' operations from the files changes no answer. -/
theorem cleanup_invisible (s : Schema) (rs : List Rec) (e : EId) (a : Attr) (v : Val) :
    let X := erasedS.run rs
    query s (lwwS.run (visible X (opsOf rs))) X e a v ↔ query s (khanaS.run rs) X e a v := by
  intro X
  unfold query
  rw [khanaS_run]
  cases hx : X e with
  | false =>
    simp only [true_and]
    exact holds_congr (congrArg Prod.fst (lww_mask X (opsOf rs) hx a v))
      (fun w => congrArg Prod.snd (lww_mask X (opsOf rs) hx a w))
  | true => simp

end Impl
