/-
# Views kept beside the khana, from its changes (DBSP, Hole 1)

Hole 1 (`Spec.Hole.Fold`) waits for "a words index, counts: anything kept ready beside the khana".  Here is how
to fill it from the khana's changes (`Views.delta`), with DBSP's algebra saying what each view costs.

`viewFold Q U hU`: a view `Q` of the khana, kept by adding `U K d` at each write, where `K` is the khana before
and `d` the write's change, and `hU : Q (K + d) = Q K + U K d`.  It is a `Fold`, so it gets every contract of
Hole 1 (the `folded` invariant, the uncertain write, `catchUp_truth`, the reader's `cut_consistent`) for nothing;
and `viewFold_run`: what it holds is `Q` of the khana, no recount.  What `U` needs:

* `linear`: a linear view (filter, projection, count) needs only the change: `U K d = Q d`.  So the count of an
  attribute (`attrCountFold`) adds the count of the change.
* `timeline`: who sees which post (a follow joined with a post's author) is bilinear (DBSP's `equi_join`), and
  needs the change joined with the khana on each side, and with itself (`timeline_step`).  A change touches one
  entity and attribute (`delta_local`), so that is a lookup on one key, not a rescan.  Over a stream of writes, it
  is DBSP's `times_incremental` (`timeline_incremental`).
* a view that is neither (`distinct` over a projection, say) needs `U` of its own: DBSP's `distinct_incremental`.
-/
import Hosigraph.Views.Delta
import Hosigraph.Hole.Fold
import DBSP.RelationalIncremental

namespace Views
open Spec DBSP ZSet

/-- One write's change, applied: the khana after is the khana before plus the change. -/
theorem zstep_eq_add (s : Schema) (K : Z[Key]) (o : Op) : zstep s K o = K + delta s K o := by
  simp [delta]

variable {B : Type} [AddCommGroup B]

/-- A view of the khana, kept by adding, at each write, what `U` makes of the khana and the change. -/
def viewFold (s : Schema) (Q : Z[Key] → B) (U : Z[Key] → Z[Key] → B) : Hole.Fold Op where
  St := Z[Key] × B
  init := (0, Q 0)
  step := fun x o => (zstep s x.1 o, x.2 + U x.1 (delta s x.1 o))

theorem viewFold_foldl (s : Schema) (Q : Z[Key] → B) (U : Z[Key] → Z[Key] → B)
    (hU : ∀ K d, Q (K + d) = Q K + U K d) (ops : List Op) (K : Z[Key]) :
    ops.foldl (viewFold s Q U).step (K, Q K) = (ops.foldl (zstep s) K, Q (ops.foldl (zstep s) K)) := by
  induction ops generalizing K with
  | nil => rfl
  | cons o ops ih =>
    show ops.foldl (viewFold s Q U).step (zstep s K o, Q K + U K (delta s K o)) = _
    rw [← hU, ← zstep_eq_add, ih]; rfl

/-- What the view holds is the view of the khana: kept write by write, never recounted. -/
theorem viewFold_run (s : Schema) (Q : Z[Key] → B) (U : Z[Key] → Z[Key] → B)
    (hU : ∀ K d, Q (K + d) = Q K + U K d) (ops : List Op) :
    (viewFold s Q U).run ops = (zfold s ops, Q (zfold s ops)) :=
  viewFold_foldl s Q U hU ops 0

/-- And so, from Hole 1: a reader's cut of the view is the view of the events up to it. -/
theorem viewFold_cut (s : Schema) (Q : Z[Key] → B) (U : Z[Key] → Z[Key] → B)
    (hU : ∀ K d, Q (K + d) = Q K + U K d) {k : Hole.Kept (viewFold s Q U)} (hi : k.Inv)
    {es' : List Op} (hg : k.events <+: es') :
    k.st.2 = Q (zfold s (es'.take k.folded)) := by
  rw [← Hole.Kept.cut_consistent hi hg, viewFold_run s Q U hU]

/-! ## Linear views: the change alone -/

/-- A linear view is kept from the change alone. -/
theorem linear_update (Q : Z[Key] → B) (hQ : ∀ x y, Q (x + y) = Q x + Q y) (K d : Z[Key]) :
    Q (K + d) = Q K + (fun _ d => Q d) K d := hQ K d

/-- The count of an attribute, a filler of Hole 1. -/
def attrCountFold (s : Schema) (a : Attr) : Hole.Fold Op := viewFold s (attrCount a) (fun _ d => attrCount a d)

theorem attrCountFold_run (s : Schema) (a : Attr) (ops : List Op) :
    ((attrCountFold s a).run ops).2 = attrCount a (zfold s ops) :=
  congrArg Prod.snd (viewFold_run s _ _ (linear_update _ (attrCount_linear a)) ops)

/-! ## The timeline: a join -/

/-- Who sees which post: `u` follows `w` (`(u, follows, w)`) and `p` is by `w` (`(p, author, w)`). -/
def timeline (follows author : Attr) (K : Z[Key]) : Z[Key × Key] :=
  equi_join (fun k : Key => k.2.2) (fun k : Key => k.2.2) (ofAttr follows K) (ofAttr author K)

theorem ofAttr_add (a : Attr) (x y : Z[Key]) : ofAttr a (x + y) = ofAttr a x + ofAttr a y :=
  filter_linear _ x y

/-- What one write changes in the timeline: the change joined with the khana before on each side, and with
itself.  Nothing else is read. -/
def timelineΔ (follows author : Attr) (K d : Z[Key]) : Z[Key × Key] :=
  equi_join (fun k : Key => k.2.2) (fun k : Key => k.2.2) (ofAttr follows d) (ofAttr author K) +
  equi_join (fun k : Key => k.2.2) (fun k : Key => k.2.2) (ofAttr follows K) (ofAttr author d) +
  equi_join (fun k : Key => k.2.2) (fun k : Key => k.2.2) (ofAttr follows d) (ofAttr author d)

theorem timeline_step (follows author : Attr) (K d : Z[Key]) :
    timeline follows author (K + d) = timeline follows author K + timelineΔ follows author K d := by
  have hb := equi_join_bilinear (A := Key) (B := Key) (fun k : Key => k.2.2) (fun k : Key => k.2.2)
  simp only [timeline, timelineΔ, ofAttr_add, hb.1, hb.2]
  abel

/-- The timeline, a filler of Hole 1. -/
def timelineFold (s : Schema) (follows author : Attr) : Hole.Fold Op :=
  viewFold s (timeline follows author) (timelineΔ follows author)

theorem timelineFold_run (s : Schema) (follows author : Attr) (ops : List Op) :
    ((timelineFold s follows author).run ops).2 = timeline follows author (zfold s ops) :=
  congrArg Prod.snd (viewFold_run s _ _ (timeline_step follows author) ops)

/-- Over a stream of writes, the join of the two attributes' changes is DBSP's incremental join. -/
theorem timeline_incremental (follows author : Attr) (s : Schema) (ops : List Op) :
    D (lifting2 (equi_join (fun k : Key => k.2.2) (fun k : Key => k.2.2))
        (lifting (ofAttr follows) (khana s ops)) (lifting (ofAttr author) (khana s ops))) =
      times_incremental (lifting2 (equi_join (fun k : Key => k.2.2) (fun k : Key => k.2.2)))
        (lifting (ofAttr follows) (deltas s ops)) (lifting (ofAttr author) (deltas s ops)) := by
  have hf := maintained (lifting (ofAttr follows)) (lifting_lti _ (ofAttr_add follows)) s ops
  have ha := maintained (lifting (ofAttr author)) (lifting_lti _ (ofAttr_add author)) s ops
  rw [hf, ha, ← equi_join_incremental, incremental2_unfold]

end Views
