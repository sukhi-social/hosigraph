/-
# Hosi: the assembly

hosigraph, as the principles shape it:

    a log of stamped records (P1)        Impl.Event, Core.History
    one store of the views (P2)          Core.Store: khana × registry × erased ids, one commutative summary
    `folded` between them                Core.Kept
    rules read the store, then the log   `Write`

* A write: check the rule on the caught-up store, append the record with the next seq, absorb it
  (`write_ready`).  The log only grows, every record was allowed by those before it.
* If absorbing fails or is not known: the rule was checked on the caught-up store all the same, the record is
  logged and not absorbed (`uncertain_inv`, `uncertain_lawful`); `recover` absorbs what is missing and keeps the log
  (`recover_ready`, `recover_log`).
* A query reads the store: the erased ids, then the khana (`answers`); a public id, the registry (`resolves`).
  Both say what Spec and Design say of the log.
* A reader takes `folded` and the store; it sees one moment (`snapshot`).
* A rebuild: chunks built alone on as many threads as there are, merged in any order (`rebuild`).

The store is a parameter: khana-rkt, Datalevin, or the monoid itself (`Store.direct`).  It is right when it obeys
`Store`'s one law, and then every theorem here holds for it.
-/
import Hosigraph.Impl.Registry

namespace Impl
open Spec Core Spec.Design

/-- Everything hosigraph keeps: one summary. -/
abbrev hosiS : Summary Rec := khanaS.pair (registryS.pair erasedS)

theorem hosiS_comm : hosiS.Comm := Summary.pair_comm khanaS_comm (Summary.pair_comm registryS_comm erasedS_comm)

theorem hosiS_run (rs : List Rec) :
    hosiS.run rs = (lwwS.run (opsOf rs), regS.run (opsOf rs), erasedS.run rs) := by
  rw [Summary.pair_run, Summary.pair_run, khanaS_run, registryS_run]; rfl

/-- A rule reads the present (the store's views) and the next event. -/
abbrev Rule := hosiS.M → Ev → Prop

/-- Design 3's rule, read off the registry: a public id goes to one entity, ever. -/
def idOnce : Rule
  | m, .op (.create e a p) => a = idAttr → (m.2.1 p).map Prod.snd = none ∨ (m.2.1 p).map Prod.snd = some e
  | _, _ => True

/-- A log in which each record was allowed by those before it. -/
inductive Lawful (r : Rule) : List Rec → Prop
  | nil : Lawful r []
  | snoc {rs : List Rec} {n : Nat} {ev : Ev} : Lawful r rs → r (hosiS.run rs) ev → Lawful r (rs ++ [(n, ev)])

structure Hosi (V : Store hosiS) where
  kept : Kept V
  next : Nat

namespace Hosi
variable {V : Store hosiS}

def Inv (h : Hosi V) : Prop := h.kept.Inv ∧ Seqs h.kept.log h.next ∧ 1 ≤ h.next
def Ready (h : Hosi V) : Prop := h.Inv ∧ h.kept.CaughtUp

def init (V : Store hosiS) : Hosi V := ⟨Kept.init V, 1⟩

theorem init_ready : (init V).Ready := ⟨⟨Kept.init_inv, Seqs.nil 1, le_rfl⟩, Kept.init_caughtUp⟩

/-- The store of a ready hosi reads the views of its log. -/
theorem read_ready {h : Hosi V} (hr : h.Ready) : V.read h.kept.st = hosiS.run h.kept.log :=
  Kept.read_now hr.1.1 hr.2

theorem seqs_snoc {h : Hosi V} (hi : h.Inv) (ev : Ev) :
    Seqs (h.kept.log ++ [(h.next, ev)]) (h.next + 1) :=
  hi.2.1.append_stamp hi.2.2 [ev]

/-- Writing: checked on the store, then logged and absorbed; or refused, and nothing changes. -/
inductive Write (r : Rule) : Hosi V → Hosi V → Prop
  | accept (h : Hosi V) (ev : Ev) : r (V.read h.kept.st) ev → Write r h ⟨h.kept.write (h.next, ev), h.next + 1⟩
  | refuse (h : Hosi V) (ev : Ev) : ¬ r (V.read h.kept.st) ev → Write r h h

theorem write_ready {r : Rule} {h h' : Hosi V} (hr : h.Ready) (hw : Write r h h') :
    h'.Ready ∧ Grows h.kept.log h'.kept.log ∧ (Lawful r h.kept.log → Lawful r h'.kept.log) := by
  cases hw with
  | accept ev hc =>
    refine ⟨⟨⟨Kept.write_inv hr.1.1 hr.2 _, seqs_snoc hr.1 ev, by have := hr.1.2.2; simp⟩, Kept.write_caughtUp hr.2 _⟩,
      grows_append _ _, fun hl => .snoc hl ?_⟩
    rwa [← read_ready hr]
  | refuse _ _ => exact ⟨hr, List.prefix_refl _, id⟩

/-- Logged, perhaps not absorbed. -/
def writeUncertain (h : Hosi V) (ev : Ev) : Hosi V := ⟨h.kept.writeUncertain (h.next, ev), h.next + 1⟩

theorem uncertain_inv {h : Hosi V} (hi : h.Inv) (ev : Ev) : (h.writeUncertain ev).Inv :=
  ⟨Kept.writeUncertain_inv hi.1 _, seqs_snoc hi ev, by simp [writeUncertain]⟩

/-- An uncertain write is checked as a certain one is, on the caught-up store: the log stays lawful. -/
theorem uncertain_lawful {r : Rule} {h : Hosi V} (hr : h.Ready) {ev : Ev} (hc : r (V.read h.kept.st) ev)
    (hl : Lawful r h.kept.log) : Lawful r (h.writeUncertain ev).kept.log :=
  .snoc hl (by rwa [← read_ready hr])

def recover (h : Hosi V) : Hosi V := ⟨h.kept.catchUp, h.next⟩

/-- Recovery absorbs; it changes no record of the log. -/
theorem recover_log (h : Hosi V) : h.recover.kept.log = h.kept.log := rfl

theorem recover_ready {h : Hosi V} (hi : h.Inv) : h.recover.Ready :=
  ⟨⟨Kept.catchUp_inv hi.1, hi.2.1, hi.2.2⟩, Kept.catchUp_caughtUp _⟩

/-- A query on the store says what Spec's fold says of the log, erased entities taken out. -/
theorem answers (s : Schema) {h : Hosi V} (hr : h.Ready) (e : EId) (a : Attr) (v : Val) :
    query s (V.read h.kept.st).1 (V.read h.kept.st).2.2 e a v ↔
      fold s ((visible (erasedS.run h.kept.log) (opsOf h.kept.log)).map Prod.snd) e a v = true := by
  rw [read_ready hr, Summary.pair_run, Summary.pair_run]
  exact query_correct s _ h.next hr.1.2.1 hr.1.2.2 e a v

/-- A public id, resolved on the store, is what Design 3's registry says. -/
theorem resolves {h : Hosi V} (hr : h.Ready) (p : PubId) :
    ((V.read h.kept.st).2.1 p).map Prod.snd = registry ((opsOf h.kept.log).map Prod.snd) p := by
  rw [read_ready hr, hosiS_run]
  exact ((registry_correct _ h.next hr.1.2.1.opsOf).2 p).symm

/-- A reader holds `folded` and the store: later, the log up to `folded` reads the same. -/
theorem snapshot {h : Hosi V} (hi : h.Inv) {log' : List Rec} (hg : Grows h.kept.log log') :
    hosiS.run (log'.take h.kept.folded) = V.read h.kept.st :=
  Kept.snapshot_consistent hi.1 hg

/-- A rebuild: chunks built alone, merged in any grouping and order, read as a ready store does. -/
theorem rebuild {h : Hosi V} (hr : h.Ready) (m : Store.Merge V) (chunks : List (List Rec))
    (hp : h.kept.log.Perm chunks.flatten) :
    V.read ((chunks.map V.build).foldr m.merge V.empty) = V.read h.kept.st := by
  rw [m.chunks hosiS_comm chunks hp, read_ready hr]

end Hosi
end Impl
