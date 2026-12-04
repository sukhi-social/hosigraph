/-
# Events, as the log keeps them

An event is an operation or an erasure.  The log stamps each with a seq as it appends it (`stampFrom`, from the
log's `next`): the only number the writer keeps besides the events.  Seqs only increase (`Seqs`); that is all any
view needs of them.
-/
import Hosigraph.Core
import Hosigraph.Spec.Khana

namespace Impl
open Spec Core

inductive Ev
  | op (o : Op)
  | erase (x : EId)

/-- A logged event: its seq, and the event. -/
abbrev Rec := Nat × Ev

def eidOf : Op → EId
  | .create e _ _ | .delete e _ _ => e

/-- The operations of a log, with their seqs. -/
def opsOf : List Rec → List (Nat × Op) := List.filterMap fun | (n, .op o) => some (n, o) | (_, .erase _) => none

theorem opsOf_append (xs ys : List Rec) : opsOf (xs ++ ys) = opsOf xs ++ opsOf ys := by
  simp [opsOf, List.filterMap_append]

def stampFrom {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | n, a :: as => (n, a) :: stampFrom (n + 1) as

theorem stampFrom_length {α : Type} (n : Nat) (as : List α) : (stampFrom n as).length = as.length := by
  induction as generalizing n with
  | nil => rfl
  | cons a as ih => simp [stampFrom, ih]

theorem stampFrom_snd {α : Type} (n : Nat) (as : List α) : (stampFrom n as).map Prod.snd = as := by
  induction as generalizing n with
  | nil => rfl
  | cons a as ih => simp [stampFrom, ih]

theorem stampFrom_mem {α : Type} {n : Nat} {as : List α} {r : Nat × α} (h : r ∈ stampFrom n as) :
    n ≤ r.1 ∧ r.1 < n + as.length := by
  induction as generalizing n with
  | nil => simp [stampFrom] at h
  | cons a as ih =>
    simp only [stampFrom, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := ih h; simp only [List.length_cons]; omega

/-- Seqs increase, start at 1, and stay below `next`. -/
def Seqs {α : Type} (rs : List (Nat × α)) (next : Nat) : Prop :=
  rs.Pairwise (fun x y => x.1 < y.1) ∧ ∀ r ∈ rs, 1 ≤ r.1 ∧ r.1 < next

theorem Seqs.nil {α : Type} (n : Nat) : Seqs ([] : List (Nat × α)) n := ⟨.nil, by simp⟩

theorem Seqs.mono {α : Type} {rs : List (Nat × α)} {n m : Nat} (h : Seqs rs n) (hle : n ≤ m) : Seqs rs m :=
  ⟨h.1, fun r hr => ⟨(h.2 r hr).1, by have := (h.2 r hr).2; omega⟩⟩

theorem Seqs.sublist {α : Type} {rs rs' : List (Nat × α)} {n : Nat} (h : Seqs rs n) (hs : rs'.Sublist rs) :
    Seqs rs' n :=
  ⟨h.1.sublist hs, fun r hr => h.2 r (hs.subset hr)⟩

theorem stampFrom_pairwise {α : Type} (n : Nat) (as : List α) :
    (stampFrom n as).Pairwise (fun x y => x.1 < y.1) := by
  induction as generalizing n with
  | nil => exact .nil
  | cons a as ih =>
    refine List.pairwise_cons.2 ⟨fun r hr => ?_, ih (n + 1)⟩
    have := stampFrom_mem hr; simp only; omega

theorem Seqs.append_stamp {α : Type} {rs : List (Nat × α)} {next : Nat} (h : Seqs rs next) (h1 : 1 ≤ next)
    (as : List α) : Seqs (rs ++ stampFrom next as) (next + as.length) := by
  refine ⟨List.pairwise_append.2 ⟨h.1, stampFrom_pairwise _ _, fun x hx y hy => ?_⟩, fun r hr => ?_⟩
  · have := (h.2 x hx).2; have := stampFrom_mem hy; omega
  · rcases List.mem_append.1 hr with hr | hr
    · have := h.2 r hr; omega
    · have := stampFrom_mem hr; omega

theorem Seqs.snoc_inv {α : Type} {xs : List (Nat × α)} {m : Nat} {a : α} {B : Nat} (h : Seqs (xs ++ [(m, a)]) B) :
    Seqs xs m ∧ 1 ≤ m ∧ m < B := by
  obtain ⟨hp, hb⟩ := h
  obtain ⟨hpx, -, hlt⟩ := List.pairwise_append.1 hp
  refine ⟨⟨hpx, fun r hr => ⟨(hb r (by simp [hr])).1, hlt r hr (m, a) (by simp)⟩⟩, hb (m, a) (by simp)⟩

theorem Seqs.opsOf {rs : List Rec} {n : Nat} (h : Seqs rs n) : Seqs (opsOf rs) n := by
  refine ⟨?_, fun r hr => ?_⟩
  · refine List.pairwise_filterMap.2 (h.1.imp fun {x y} hxy => ?_)
    rcases x with ⟨i, _ | _⟩ <;> rcases y with ⟨j, _ | _⟩ <;> simp_all
  · obtain ⟨⟨i, ev⟩, hm, he⟩ := List.mem_filterMap.1 hr
    rcases ev with o | x <;> simp at he
    subst he; exact h.2 _ hm

end Impl
