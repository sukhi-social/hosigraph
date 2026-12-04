/-
# The khana as a stream of changes (DBSP)

DBSP's view of a database: a Z-set (a finite map to ℤ) of rows, and a stream of changes, each a Z-set; the
database at each time is the integral `I` of the changes, and a view kept by applying a linear query to each change
and integrating is the query of the database.

The khana is such a database.  As a Z-set it holds each fact that holds with weight 1 (`zfold`, which says what
Spec's fold says: `zfold_rep`; so it is a set, `zfold_is_set`).  A write's change is what it does to that set
(`delta`): +1 for a fact it makes hold, −1 for one it ends, and a create of a one-valued attribute ends the old
value as it starts the new one.  The changes are not the events: a create of a fact that already holds changes
nothing, and a one-valued create can change two facts.  They touch only the written (entity, attribute)
(`delta_local`), with weights −1, 0 or 1 (`deltas_abs_le_one`).

* `khana_integral`: the khana over time is the integral of its changes (and the changes are its derivative).
* `maintained`: any view that is linear and time-invariant (DBSP's `lti`: a filter, a projection, a count) is
  kept by applying it to each change and integrating.  `attr_count_maintained`, for example: the number of
  facts of one attribute is kept by adding up, write by write, the count of the change; no recount.
* `lww_zset`: Impl's khana (`Lww`) holds a fact exactly when its weight here is 1.
-/
import Hosigraph.Impl.Khana
import DBSP.RelationalIncremental
import DBSP.Aggregation

namespace Views
open Spec DBSP ZSet

/-- A fact: entity, attribute, value. -/
abbrev Key := EId × Attr × Val

/-- One operation, on the khana as a Z-set. -/
def zstep (s : Schema) (K : Z[Key]) : Op → Z[Key]
  | .create e a v =>
      DBSP.filter (fun k : Key => ¬ (k.1 = e ∧ k.2.1 = a ∧ (s.card a = .one ∨ k.2.2 = v))) K + {(e, a, v)}
  | .delete e a v => DBSP.filter (fun k : Key => k ≠ (e, a, v)) K

def zfold (s : Schema) (ops : List Op) : Z[Key] := ops.foldl (zstep s) 0

/-- The Z-set has weight 1 on the facts that hold, 0 elsewhere. -/
def Rep (K : Z[Key]) (f : Facts) : Prop := ∀ k : Key, K k = if f k.1 k.2.1 k.2.2 then 1 else 0

theorem zstep_rep (s : Schema) {K : Z[Key]} {f : Facts} (h : Rep K f) (o : Op) : Rep (zstep s K o) (step s f o) := by
  rintro ⟨e', a', v'⟩
  have hk := h (e', a', v')
  cases o with
  | create e a v =>
    simp only [zstep, step, ZSet.add_apply, DBSP.filter_apply, single_apply, Prod.mk.injEq] at hk ⊢
    by_cases he : e' = e <;> by_cases ha : a' = a <;> by_cases hv : v' = v <;>
      cases hc : s.card a <;> cases hf : f e' a' v' <;> simp_all [@eq_comm _ e' e, @eq_comm _ a' a, @eq_comm _ v' v]
  | delete e a v =>
    simp only [zstep, step, DBSP.filter_apply] at hk ⊢
    by_cases he : e' = e <;> by_cases ha : a' = a <;> by_cases hv : v' = v <;> simp_all

theorem foldl_rep (s : Schema) (ops : List Op) {K : Z[Key]} {f : Facts} (h : Rep K f) :
    Rep (ops.foldl (zstep s) K) (ops.foldl (step s) f) := by
  induction ops generalizing K f with
  | nil => exact h
  | cons o ops ih => exact ih (zstep_rep s h o)

/-- The Z-set khana says what Spec's fold says. -/
theorem zfold_rep (s : Schema) (ops : List Op) : Rep (zfold s ops) (fold s ops) :=
  foldl_rep s ops (fun k => by simp [Facts.empty])

theorem zfold_is_set (s : Schema) (ops : List Op) : is_set (zfold s ops) := by
  intro k hk
  have h := zfold_rep s ops k
  have hne : zfold s ops k ≠ 0 := DFinsupp.mem_support_iff.1 hk
  split_ifs at h with hf
  · exact h
  · exact absurd h hne

/-- What one operation changes. -/
def delta (s : Schema) (K : Z[Key]) (o : Op) : Z[Key] := zstep s K o - K

/-- A change touches only the written entity and attribute. -/
theorem delta_local (s : Schema) (K : Z[Key]) (o : Op) (k : Key) (hk : delta s K o k ≠ 0) :
    k.1 = Impl.eidOf o ∧ k.2.1 = (match o with | .create _ a _ | .delete _ a _ => a) := by
  obtain ⟨e', a', v'⟩ := k
  cases o with
  | create e a v =>
    simp only [delta, zstep, ZSet.sub_apply, ZSet.add_apply, DBSP.filter_apply, single_apply,
      Prod.mk.injEq, Impl.eidOf] at hk ⊢
    by_contra hne
    apply hk
    have : ¬ (e' = e ∧ a' = a ∧ (s.card a = .one ∨ v' = v)) := fun h => hne ⟨h.1, h.2.1⟩
    have : ¬ (e = e' ∧ a = a' ∧ v = v') := fun h => hne ⟨h.1.symm, h.2.1.symm⟩
    simp_all
  | delete e a v =>
    simp only [delta, zstep, ZSet.sub_apply, DBSP.filter_apply, ne_eq, Prod.mk.injEq, Impl.eidOf] at hk ⊢
    by_contra hne
    apply hk
    have : ¬ (e' = e ∧ a' = a ∧ v' = v) := fun h => hne ⟨h.1, h.2.1⟩
    simp_all

/-! ## Over time -/

/-- The khana after each write: at time `n`, after the first `n + 1` operations (unchanged past the end). -/
def khana (s : Schema) (ops : List Op) : Stream Z[Key] := fun n => zfold s (ops.take (n + 1))

/-- The change at each time: the `n`-th operation's change (none past the end). -/
def deltas (s : Schema) (ops : List Op) : Stream Z[Key] := fun n =>
  match ops[n]? with
  | some o => delta s (zfold s (ops.take n)) o
  | none => 0

theorem zfold_take_succ (s : Schema) (ops : List Op) (n : ℕ) :
    zfold s (ops.take (n + 1)) = zfold s (ops.take n) + deltas s ops n := by
  rw [List.take_add_one, zfold, List.foldl_append, ← zfold]
  unfold deltas
  cases ops[n]? with
  | none => simp
  | some o => simp [delta]

/-- The khana is the integral of its changes; the changes are its derivative. -/
theorem khana_derivative (s : Schema) (ops : List Op) : D (khana s ops) = deltas s ops := by
  funext n
  cases n with
  | zero =>
    rw [derivative_0]
    show zfold s (ops.take 1) = _
    rw [zfold_take_succ]; simp [zfold]
  | succ n =>
    rw [derivative_difference_t _ _ (Nat.succ_pos n)]
    show zfold s (ops.take (n + 1 + 1)) - zfold s (ops.take (n + 1 - 1 + 1)) = _
    rw [Nat.add_sub_cancel, zfold_take_succ]; abel

theorem khana_integral (s : Schema) (ops : List Op) : I (deltas s ops) = khana s ops :=
  ((derivative_integral_inverse _ _).2 (khana_derivative s ops)).symm

/-- Each change is a set difference: weights −1, 0 or 1. -/
theorem deltas_abs_le_one (s : Schema) (ops : List Op) (n : ℕ) (k : Key) : |deltas s ops n k| ≤ 1 := by
  rw [← khana_derivative]
  have rep := fun m => zfold_rep s (ops.take m) k
  cases n with
  | zero =>
    rw [derivative_0]; show |zfold s (ops.take 1) k| ≤ 1
    rw [rep]; split_ifs <;> norm_num
  | succ n =>
    rw [derivative_difference_t _ _ (Nat.succ_pos n)]
    show |zfold s (ops.take (n + 1 + 1)) k - zfold s (ops.take (n + 1 - 1 + 1)) k| ≤ 1
    rw [rep, rep]; split_ifs <;> norm_num

/-- A linear, time-invariant view is kept by applying it to each change and integrating. -/
theorem maintained {B : Type} [AddCommGroup B] (Q : operator Z[Key] B) (hQ : lti Q) (s : Schema) (ops : List Op) :
    Q (khana s ops) = I (Q (deltas s ops)) := by
  rw [← khana_integral]
  exact (derivative_integral_inverse _ _).2
    ((incremental_unfold Q _).symm.trans (congrFun (lti_incremental Q hQ) (deltas s ops)))

/-- The facts of one attribute. -/
def ofAttr (a : Attr) (K : Z[Key]) : Z[Key] := DBSP.filter (fun k : Key => k.2.1 = a) K

/-- How many facts of attribute `a` hold. -/
def attrCount (a : Attr) (K : Z[Key]) : ℤ := count (ofAttr a K)

theorem attrCount_linear (a : Attr) (x y : Z[Key]) : attrCount a (x + y) = attrCount a x + attrCount a y := by
  simp only [attrCount, ofAttr, filter_linear, count_linear]

/-- The count of an attribute, kept write by write: the count after `n` writes is the sum of the changes' counts. -/
theorem attr_count_maintained (a : Attr) (s : Schema) (ops : List Op) (n : ℕ) :
    attrCount a (khana s ops n) = I (lifting (attrCount a) (deltas s ops)) n := by
  have := maintained (lifting (attrCount a)) (lifting_lti _ (attrCount_linear a)) s ops
  exact congrFun this n

/-! ## Impl's khana -/

/-- Impl's khana holds a fact exactly when the Z-set khana has it with weight 1. -/
theorem lww_zset (s : Schema) (rs : List (Nat × Op)) (B : Nat) (h : Impl.Seqs rs B) (hB : 1 ≤ B)
    (e : EId) (a : Attr) (v : Val) :
    Impl.holds s (Impl.lwwS.run rs) e a v ↔ zfold s (rs.map Prod.snd) (e, a, v) = 1 := by
  rw [(Impl.lww_correct s rs B h hB).2, zfold_rep]
  split_ifs with hf <;> simp [hf]

end Views
