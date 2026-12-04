-- Copyright 2022-2023 VMware, Inc.
-- SPDX-License-Identifier: BSD-2-Clause
-- Ported from Lean 3 (src/relational_example.lean) to Lean 4.  The Lean 3 file built the optimised
-- query with a `sig`/`same` device that let tactics discover it; here the optimised query `Vopt` is
-- written out and `v_opt_ok` proves it equal to the original on bags.
import DBSP.RelationalIncremental

/-!
# A worked relational example

The query from the DBSP paper:

```sql
CREATE VIEW v AS
SELECT DISTINCT t1.x, t2.y FROM
  (SELECT t.x, t.id FROM t WHERE t.a > 2) AS t1
  JOIN (SELECT r.id, r.y FROM r WHERE r.s > 5) AS t2 ON t1.id = t2.id
```

It is translated to Z-sets (`V`), its `distinct`s are removed (`Vopt`, equal on bags), and it is
incrementalised into a circuit (`VΔ`) that uses `distinct_incremental` and the bilinear join.
-/

namespace DBSP

open ZSet

/-- The schemas of the two tables and of the fields the query uses. -/
structure Schema where
  T : Type
  R : Type
  σT : T → Prop
  σR : R → Prop
  T1X : Type
  T2Y : Type
  Id : Type
  π1 : T → T1X × Id
  π2 : R → Id × T2Y

def πxy (S : Schema) (t : (S.T1X × S.Id) × (S.Id × S.T2Y)) : S.T1X × S.T2Y := (t.1.1, t.2.2)

/-- The decidability the Z-set operators need. -/
class SchemaOk (S : Schema) where
  i1 : DecidableEq S.T
  i2 : DecidableEq S.R
  i3 : DecidablePred S.σT
  i4 : DecidablePred S.σR
  i5 : DecidableEq S.T1X
  i6 : DecidableEq S.T2Y
  i7 : DecidableEq S.Id

attribute [instance] SchemaOk.i1 SchemaOk.i2 SchemaOk.i3 SchemaOk.i4 SchemaOk.i5 SchemaOk.i6 SchemaOk.i7

variable (S : Schema) [SchemaOk S]

def t1 : Z[S.T] → Z[S.T1X × S.Id] := fun t => distinct (ZSet.map S.π1 (distinct (filter S.σT (distinct t))))

def t2 : Z[S.R] → Z[S.Id × S.T2Y] := fun r => distinct (ZSet.map S.π2 (distinct (filter S.σR (distinct r))))

/-- The query as translated, with a `distinct` after every set operator. -/
def V : Z[S.T] → Z[S.R] → Z[S.T1X × S.T2Y] :=
  fun t r => distinct (ZSet.map (πxy S) (equi_join Prod.snd Prod.fst (t1 S t) (t2 S r)))

/-- `f1` and `f2` agree on bags. -/
def pos_equiv {A B : Type} [DecidableEq A] [DecidableEq B] (f1 f2 : Z[A] → Z[B]) : Prop :=
  ∀ i, is_bag i → f1 i = f2 i

def pos_equiv2 {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f1 f2 : Z[A] → Z[B] → Z[C]) : Prop :=
  ∀ i1 i2, is_bag i1 → is_bag i2 → f1 i1 i2 = f2 i1 i2

/-- The projection with filter, with its `distinct`s removed. -/
theorem map_filter_dedup {A B : Type} [DecidableEq A] [DecidableEq B] (f : A → B) (p : A → Prop)
    [DecidablePred p] (t : Z[A]) (hpos : is_bag t) :
    distinct (ZSet.map f (distinct (filter p (distinct t)))) = distinct (ZSet.map f (filter p t)) := by
  rw [map_distinct_dedup _ _ (filter_pos p _ (distinct_is_bag t)), filter_distinct_comm,
    map_distinct_dedup _ _ (filter_pos p t hpos)]

theorem t1_opt_ok (t : Z[S.T]) (hpos : is_bag t) : t1 S t = distinct (ZSet.map S.π1 (filter S.σT t)) :=
  map_filter_dedup _ _ t hpos

theorem t2_opt_ok (r : Z[S.R]) (hpos : is_bag r) : t2 S r = distinct (ZSet.map S.π2 (filter S.σR r)) :=
  map_filter_dedup _ _ r hpos

/-- The optimised Z-set query from the paper: a single `distinct`. -/
def Vopt (t1 : Z[S.T]) (t2 : Z[S.R]) : Z[S.T1X × S.T2Y] :=
  distinct (ZSet.map (πxy S)
    (equi_join Prod.snd Prod.fst (ZSet.map S.π1 (filter S.σT t1)) (ZSet.map S.π2 (filter S.σR t2))))

theorem v_opt_ok : pos_equiv2 (V S) (Vopt S) := by
  intro i1 i2 hpos1 hpos2
  have hb1 := map_pos S.π1 _ (filter_pos S.σT i1 hpos1)
  have hb2 := map_pos S.π2 _ (filter_pos S.σR i2 hpos2)
  unfold V Vopt
  rw [t1_opt_ok S i1 hpos1, t2_opt_ok S i2 hpos2, join_distinct_comm _ _ _ _ hb1 hb2,
    map_distinct_dedup _ _ (equi_join_pos _ _ _ _ hb1 hb2)]

/-- The incremental circuit: `distinct_incremental` after the incremental join. -/
def VΔ (t1 : Stream Z[S.T]) (t2 : Stream Z[S.R]) : Stream Z[S.T1X × S.T2Y] :=
  distinct_incremental (lifting (ZSet.map (πxy S)) (times_incremental (lifting2 (equi_join Prod.snd Prod.fst))
    (lifting (ZSet.map S.π1) (lifting (filter S.σT) t1))
    (lifting (ZSet.map S.π2) (lifting (filter S.σR) t2))))

theorem VΔ_ok : incremental2 (lifting2 (Vopt S)) = VΔ S := by
  funext a b
  rw [incremental2_unfold]
  show D (lifting distinct (lifting (ZSet.map (πxy S)) (lifting2 (equi_join Prod.snd Prod.fst)
      (lifting (ZSet.map S.π1) (lifting (filter S.σT) (I a)))
      (lifting (ZSet.map S.π2) (lifting (filter S.σR) (I b)))))) = _
  rw [D_push (lifting distinct), D_push (lifting (ZSet.map (πxy S))), map_incremental,
    D_push2 (lifting2 (equi_join Prod.snd Prod.fst)),
    D_push (lifting (ZSet.map S.π1)), map_incremental, D_push (lifting (filter S.σT)), filter_incremental,
    D_push (lifting (ZSet.map S.π2)), map_incremental, D_push (lifting (filter S.σR)), filter_incremental,
    integral_derivative, integral_derivative, distinct_incremental_ok, equi_join_incremental]
  rfl

end DBSP
