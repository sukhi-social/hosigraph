/-
# The reader's promise, in CSLib's consistency hierarchy

CSLib formalizes Burckhardt's consistency models (linearizability, sequential consistency, causal consistency,
basic eventual consistency) for histories of calls.  hosigraph is a data type in that sense (`hosiDT`): a write
answers an acknowledgement, and a read answers the views of the writes it sees.  Because the views commute and
are idempotent (`Impl.Lattice`), a read's answer depends only on *which* writes it sees: that is what makes the
data type well defined (`rval_equiv`), with no order of the writes to agree on.

* `linearizable`: a run in which each call takes effect at one moment inside its own interval, a read
  answering the views of the writes that took effect before it, is linearizable.  This is the promise of
  khana-rkt-main for readers in the writer's process (the write's khana commit is before it returns) and, in
  shared mode, for readers in other processes (the commit is on the disk before the write returns).
* `weak_not_sequential`: the weaker setting (the tail and the khana fsynced side by side) is not even
  sequentially consistent.  A reader sees a write whose khana commit reached the disk; the process dies before
  the tail's fsync, so the write never returns and the reopen makes the khana again without it; the same reader
  reads again and does not see it.  No abstract execution explains that history.
-/
import Hosigraph.Impl.Lattice
import Cslib.Computability.Distributed.Consistency.Hierarchy
import Mathlib.Algebra.BigOperators.Finprod

namespace Impl.Consistency
open Cslib DistributedConsistency Relation Core Spec

/-- A call: a write of a record (the event, with the seq the log gave it), or a read. -/
inductive Call
  | write (r : Rec)
  | read

/-- The views, as a commutative monoid. -/
instance hosiComm : CommMonoid hosiS.M := { hosiS.mon with mul_comm := hosiS_comm }

/-- What a call adds to the views. -/
def contrib : Call → hosiS.M
  | .write r => hosiS.of r
  | .read => 1

/-- hosigraph as a replicated data type: a write answers `1`; a read, the product of what the calls it sees add. -/
noncomputable def hosiDT (Event : Type) : ReplicatedDataType Event Call hosiS.M where
  rval o c := match o with
    | .write _ => some 1
    | .read => some (∏ᶠ x ∈ c.events, contrib (c.op x))
  rval_equiv o c1 c2 e := by
    cases o with
    | write _ => rfl
    | read =>
      show some _ = some _
      rw [← finprod_set_coe_eq_finprod_mem, ← finprod_set_coe_eq_finprod_mem]
      exact congrArg some (finprod_eq_of_bijective e.equiv e.equiv.bijective fun x => by rw [e.op_equiv x])

/-- In a commutative idempotent monoid, a product depends only on which elements other than `1` occur. -/
theorem prod_eq_of_mem_iff {l1 l2 : List hosiS.M} (h : ∀ m, m = 1 ∨ m ∈ l1 ↔ m = 1 ∨ m ∈ l2) :
    l1.prod = l2.prod := by
  let S : Summary hosiS.M := ⟨hosiS.M, id⟩
  have key : S.run (1 :: l1) = S.run (1 :: l2) :=
    S.run_eq_of_mem_iff hosiS_comm hosiS_idem fun m => by simp only [List.mem_cons]; exact h m
  simpa [Summary.run_cons, Summary.run, S] using key

/-! ## Runs whose calls take effect inside their intervals -/

/-- A run: each call has a session, an interval `[inv, ret]` and a moment `eff` inside it at which it takes
effect (a write: its khana commit; a read: its snapshot), and an answer.  Calls of one session do not overlap.
A read answers the views of a log holding exactly the writes that took effect before it (Impl's `snapshot`). -/
structure Run (Event Session : Type) where
  se : Event → Session
  call : Event → Call
  inv : Event → ℕ
  ret : Event → ℕ
  eff : Event → ℕ
  answer : Event → hosiS.M
  inv_le_eff : ∀ x, inv x ≤ eff x
  eff_le_ret : ∀ x, eff x ≤ ret x
  eff_inj : Function.Injective eff
  session : ∀ x y, se x = se y → x ≠ y → ret x < inv y ∨ ret y < inv x
  writes : ∀ x r, call x = .write r → answer x = 1
  reads : ∀ x, call x = .read →
    ∃ L : List Rec, answer x = hosiS.run L ∧ ∀ r, r ∈ L ↔ ∃ y, call y = .write r ∧ eff y < eff x

namespace Run
variable {Event Session : Type} (R : Run Event Session)

theorem rb_irrefl (x : Event) : ¬ R.ret x < R.inv x := by
  have := R.inv_le_eff x; have := R.eff_le_ret x; omega

theorem rb_trans {a b c : Event} (h1 : R.ret a < R.inv b) (h2 : R.ret b < R.inv c) : R.ret a < R.inv c := by
  have := R.inv_le_eff b; have := R.eff_le_ret b; omega

theorem lt_of_transGen {a b : Event} (h : TransGen (fun x y => R.eff x < R.eff y) a b) : R.eff a < R.eff b := by
  induction h with
  | single h => exact h
  | tail _ h ih => exact ih.trans h

variable [Finite Event]

/-- The history: the calls, their answers, and "returned before" from the intervals. -/
def history : History Event Call hosiS.M Session where
  op := R.call
  se := R.se
  rval x := some (R.answer x)
  rb x y := R.ret x < R.inv y
  rb_strict_order :=
    { irrefl := fun x h => by have := R.inv_le_eff x; have := R.eff_le_ret x; omega
      trans := fun a b c h1 h2 => by have := R.inv_le_eff b; have := R.eff_le_ret b; omega }
  rb_pred_finite _ := Set.toFinite _
  rb_interval_order :=
    ⟨{ irrefl := fun x h => by have := R.inv_le_eff x; have := R.eff_le_ret x; omega
       trans := fun a b c h1 h2 => by have := R.inv_le_eff b; have := R.eff_le_ret b; omega },
     fun a1 b1 a2 b2 ⟨h1, h2⟩ => by
       have := R.inv_le_eff b1; have := R.eff_le_ret b1; have := R.inv_le_eff a2; have := R.eff_le_ret a2
       omega⟩
  rb_rval_ne_none _ _ _ := by simp
  so_strict_total_order s :=
    { trichotomous := fun ⟨a, ha⟩ ⟨b, hb⟩ h1 h2 => by
        by_contra hne
        have hne' : a ≠ b := fun h => hne (Subtype.ext h)
        rcases R.session a b (ha.trans hb.symm) hne' with h | h
        · exact h1 ⟨ha, hb, h⟩
        · exact h2 ⟨hb, ha, h⟩
      irrefl := fun x h => R.rb_irrefl _ h.2.2
      trans := fun a b c h1 h2 => ⟨h1.1, h2.2.1, R.rb_trans h1.2.2 h2.2.2⟩ }

/-- The execution: every call is visible to the calls that take effect after it, in that order. -/
def exec : AbstractExecution Event Call hosiS.M Session where
  toHistory := R.history
  vis x y := R.eff x < R.eff y
  ar x y := R.eff x < R.eff y
  vis_acyclic := ⟨fun x h => lt_irrefl _ (R.lt_of_transGen h)⟩
  vis_pred_finite _ := Set.toFinite _
  ar_strict_total_order :=
    { trichotomous := fun a b h1 h2 => R.eff_inj (by omega)
      irrefl := fun x h => lt_irrefl _ h
      trans := fun a b c h1 h2 => h1.trans h2 }

/-- A read's answer is the product over the calls before it. -/
theorem read_answer {x : Event} (hx : R.call x = .read) :
    R.answer x = ∏ᶠ y ∈ {y | R.eff y < R.eff x}, contrib (R.call y) := by
  obtain ⟨L, hL, hmem⟩ := R.reads x hx
  have hfin : {y | R.eff y < R.eff x}.Finite := Set.toFinite _
  rw [hL, finprod_mem_eq_finite_toFinset_prod _ hfin, ← Finset.prod_map_toList]
  apply prod_eq_of_mem_iff
  intro m
  simp only [List.mem_map, Set.Finite.mem_toFinset, Finset.mem_toList, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact .inl rfl
    · obtain ⟨y, hy, hlt⟩ := (hmem r).1 hr
      exact .inr ⟨y, hlt, by rw [hy]; rfl⟩
  · rintro (rfl | ⟨y, hlt, rfl⟩)
    · exact .inl rfl
    · cases hy : R.call y with
      | read => exact .inl (by simp [contrib])
      | write r => exact .inr ⟨r, (hmem r).2 ⟨y, hy, hlt⟩, by rfl⟩

/-- Calls that take effect inside their intervals: linearizable. -/
theorem linearizable : R.history.Satisfies (fun a => a.Linearizability (hosiDT Event)) := by
  refine ⟨R.exec, rfl, ⟨∅, by simp, fun x y => by simp [exec]⟩, ?_, ?_⟩
  · intro x y (h : R.ret x < R.inv y)
    show R.eff x < R.eff y
    have := R.eff_le_ret x; have := R.inv_le_eff y; omega
  · intro x
    show some (R.answer x) = (hosiDT Event).rval (R.call x) _
    cases hx : R.call x with
    | write r => exact congrArg some (R.writes x r hx)
    | read => exact congrArg some (R.read_answer hx)

/-- So sequentially consistent too, and causally consistent (CSLib's hierarchy). -/
theorem sequentiallyConsistent : R.history.Satisfies (fun a => a.SequentialConsistency (hosiDT Event)) := by
  obtain ⟨a, ha, hl⟩ := R.linearizable
  exact ⟨a, ha, linearizability_imp_sequentialConsistency hl⟩

end Run

/-! ## The weaker setting: not sequentially consistent -/

/-- Three calls: a write that never returns, and two reads by one reader, one after the other. -/
inductive E3
  | w | r1 | r2
  deriving DecidableEq

instance : Finite E3 := Finite.of_injective (fun | .w => (0 : Fin 3) | .r1 => 1 | .r2 => 2)
  (by intro a b h; cases a <;> cases b <;> simp_all)

/-- The record written. -/
def rec0 : Rec := (1, .op (.create 0 0 0))

theorem rec0_ne : hosiS.of rec0 ≠ 1 := by
  intro h
  have := congrArg (fun m : hosiS.M => (m.1 : Lww) 0 0 0) h
  simp [rec0, hosiS, khanaS, Summary.pair, cellOf] at this
  exact absurd this (by decide)

/-- The reader (session `true`) sees the write, then, after the writer died before the tail was fsynced and the
reopen made the khana again, does not. -/
def weakHistory : History E3 Call hosiS.M Bool where
  op | .w => .write rec0 | _ => .read
  se | .w => false | _ => true
  rval | .w => none | .r1 => some (hosiS.of rec0) | .r2 => some 1
  rb x y := x = .r1 ∧ y = .r2
  rb_strict_order :=
    { irrefl := fun x h => by rcases h with ⟨rfl, h⟩; cases h
      trans := fun a b c h1 h2 => by rcases h1 with ⟨-, rfl⟩; rcases h2 with ⟨h, -⟩; cases h }
  rb_pred_finite _ := Set.toFinite _
  rb_interval_order :=
    ⟨{ irrefl := fun x h => by rcases h with ⟨rfl, h⟩; cases h
       trans := fun a b c h1 h2 => by rcases h1 with ⟨-, rfl⟩; rcases h2 with ⟨h, -⟩; cases h },
     fun a1 b1 a2 b2 ⟨⟨h1, h2⟩, h3, h4⟩ => .inl ⟨h1, h4⟩⟩
  rb_rval_ne_none x y h := by rcases h with ⟨rfl, -⟩; simp
  so_strict_total_order s :=
    { trichotomous := fun ⟨a, ha⟩ ⟨b, hb⟩ h1 h2 => by
        apply Subtype.ext
        simp only [Set.mem_ofPred_eq] at ha hb
        cases a <;> cases b <;> dsimp only at ha hb <;> subst ha <;>
          first | rfl | exact absurd hb (by decide) | simp_all [BaseHistory.so, restrict]
      irrefl := fun ⟨x, _⟩ ⟨_, _, h⟩ => by rcases h with ⟨rfl, h⟩; cases h
      trans := fun ⟨a, _⟩ ⟨b, _⟩ ⟨c, _⟩ ⟨_, _, h1⟩ ⟨_, _, h2⟩ => by
        rcases h1 with ⟨-, rfl⟩; rcases h2 with ⟨h, -⟩; cases h }

theorem weak_not_sequential : ¬ weakHistory.Satisfies (fun a => a.SequentialConsistency (hosiDT E3)) := by
  rintro ⟨a, ha, ⟨xs, hxs, hvis⟩, hrmw, hrval⟩
  have hop : a.op = weakHistory.op := congrArg (·.op) ha
  have hrv : a.rval = weakHistory.rval := congrArg (·.rval) ha
  have hse : a.se = weakHistory.se := congrArg (·.se) ha
  have hrb : a.rb = weakHistory.rb := congrArg (·.rb) ha
  -- only the write adds anything
  have honly : ∀ y, y ≠ E3.w → contrib (a.op y) = 1 := by
    intro y hy; rw [hop]; cases y <;> first | exact absurd rfl hy | rfl
  -- r1 saw the write
  have h1 := hrval .r1
  rw [hrv, hop] at h1
  simp only [weakHistory, hosiDT, AbstractExecution.context, Option.some.injEq] at h1
  have hw1 : a.vis .w .r1 := by
    by_contra hn
    apply rec0_ne
    rw [h1]
    exact finprod_mem_eq_one_of_forall_eq_one fun y hy => honly y (fun h => hn (h ▸ hy))
  -- r1 returned before r2 in one session, so r2 sees what r1 saw
  have h12 : a.vis .r1 .r2 := hrmw true .r1 .r2 ⟨by rw [hse]; rfl, by rw [hse]; rfl, by rw [hrb]; exact ⟨rfl, rfl⟩⟩
  have har : a.ar .w .r2 :=
    a.ar_strict_total_order.trans _ _ _ ((hvis _ _).1 hw1).1 ((hvis _ _).1 h12).1
  have hw2 : a.vis .w .r2 := (hvis _ _).2 ⟨har, ((hvis _ _).1 hw1).2⟩
  -- but r2 answered without it
  have h2 := hrval .r2
  rw [hrv, hop] at h2
  simp only [weakHistory, hosiDT, AbstractExecution.context, Option.some.injEq] at h2
  apply rec0_ne
  rw [h2, ← finprod_mem_inter_mulSupport]
  have hsupp : predecessors a.vis E3.r2 ∩ Function.mulSupport (fun y => contrib (a.op y)) = {E3.w} := by
    ext y
    simp only [Set.mem_inter_iff, Function.mem_mulSupport, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hy⟩; by_contra hne; exact hy (honly y hne)
    · rintro rfl; refine ⟨hw2, ?_⟩; rw [hop]; exact rec0_ne
  rw [hsupp, finprod_mem_singleton, hop]
  rfl

end Impl.Consistency
