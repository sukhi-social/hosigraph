/-
# P1 and the reader's cut, as an Iris resource

Iris's `MaxPrefixList` is the resource algebra of a list that only grows: two pieces compose when one is a prefix
of the other, and the composition is the longer.  hosigraph's history is such a list (P1), and a reader's view is
a piece of it.  Read through it:

* `seen_included`: a reader's snapshot is included in the history exactly when it is a prefix of it.
* `snapshots_agree`: two snapshots compose (are valid together) exactly when one is a prefix of the other; so
  any two readers' views are in one line, never two different pasts.
* `history_absorbs`: the history composed with a reader's snapshot is the history: the snapshot adds nothing,
  and the reader keeps it as a duplicable fact (`MaxPrefixList` is all core).
* `write_update`: the writer appending is a local update, which every reader's snapshot survives (`seen_stays`).
* `cut_consistent`: whatever view a reader folds from its snapshot is the view of the history up to that point,
  for every later history; that is Hole 1's `cut_consistent`, from the resource's side.

These are the facts an Iris proof of the in-process reader (a reader of the published view, TODO's "A read
never waits for a write") would stand on.
-/
import Iris.Algebra.MaxPrefixList
import Hosigraph.Hole.Fold

namespace Ghost
open Iris OFE ORA

local stepindex Nat

variable {E : Type}

local instance : OFE E := OFE.ofDiscrete E

/-- A history, or a reader's snapshot of it. -/
abbrev snap (l : List E) : MaxPrefixList E := MaxPrefixList.toMaxPrefixList l

theorem seen_included {seen h : List E} : snap seen ≼ snap h ↔ seen <+: h :=
  MaxPrefixList.toMaxPrefixList_inc_iff

theorem snapshots_agree {l1 l2 : List E} : ✓ (snap l1 • snap l2) ↔ l1 <+: l2 ∨ l2 <+: l1 :=
  MaxPrefixList.toMaxPrefixList_op_valid

theorem history_absorbs {seen h : List E} (hs : seen <+: h) : snap h • snap seen = snap h :=
  MaxPrefixList.toMaxPrefixList_op_right hs

theorem write_update {h : List E} (e : E) :
    (snap h, snap h) ~l~> (snap (h ++ [e]), snap (h ++ [e])) :=
  MaxPrefixList.local_update (List.prefix_append h [e])

/-- A snapshot stays valid with the history, whatever the writer appends. -/
theorem seen_stays {seen h h' : List E} (hs : snap seen ≼ snap h) (hg : h <+: h') : ✓ (snap h' • snap seen) :=
  snapshots_agree.2 (.inr ((seen_included.1 hs).trans hg))

/-- The reader's view, folded from its snapshot, is the view of any later history up to the snapshot's end. -/
theorem cut_consistent (F : Spec.Hole.Fold E) {seen h : List E} (hs : snap seen ≼ snap h) :
    F.run (h.take seen.length) = F.run seen := by
  obtain ⟨t, rfl⟩ := seen_included.1 hs
  simp

end Ghost
