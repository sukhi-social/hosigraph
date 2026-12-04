
/-
  Differential test of `Lasso.InternNat.checkFair` against the shipped `modelCheckFairRoutedOfStep`, on
  pseudo-random systems and fairness-shaped properties over `Nat` atoms. System states are strings, so ids and
  states differ. Atoms `0`–`2` label states; `3` is an edge atom, read by steps only.

  For every (system, property): the same verdict; on `.empty` the same explored count; on `.nonEmpty` the
  interned lasso is a real lasso of the system. Prune-routed properties must be answered by the core itself,
  never by the fallback.
-/
import Lasso.InternNat
import LassoTests.TestUtil

namespace Lasso.Tests.InternNat

open Lasso Lasso.Tests

/-! ## Pseudo-random systems -/

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- `k` pseudo-random draws below `bound`, and the next seed. -/
def draws (seed bound k : Nat) : List Nat × Nat := Id.run do
  let mut s := seed
  let mut out := []
  for _ in [:k] do
    s := lcg s
    out := (s / 65536 % bound) :: out
  return (out.reverse, s)

structure Sys where
  n : Nat
  label : Array (Std.HashSet Nat)
  steps : Array (Array (LStep Nat Nat))

def name (i : Nat) : String := s!"s{i}"

def nameIdx (s : String) : Nat := (s.drop 1).toNat!

/-- A system of `n` states. Each state reads a subset of atoms `0..2`, has up to three steps (a few none), and a
step carries the edge atom `3` one time in three. -/
def genSys (seed n : Nat) : Sys × Nat := Id.run do
  let mut s := seed
  let mut label := #[]
  let mut steps := #[]
  for _ in [:n] do
    let (bits, s') := draws s 8 1
    s := s'
    let b := bits.headD 0
    label := label.push ((List.range 3).filter (fun a => b >>> a % 2 == 1) |> Std.HashSet.ofList)
    let (k, s') := draws s 7 1
    s := s'
    -- 0 steps with probability 1/7, else 1 to 3
    let k := match k.headD 0 with | 0 => 0 | 1 | 2 | 3 => 1 | 4 | 5 => 2 | _ => 3
    let (tgts, s') := draws s n k
    s := s'
    let (tks, s') := draws s 3 k
    s := s'
    steps := steps.push ((tgts.zip tks).toArray.map fun (t, e) =>
      ((if e == 0 then ({3} : Std.HashSet Nat) else ∅), t))
  return (⟨n, label, steps⟩, s)

def Sys.stepFn (sys : Sys) : LSys.StepFn Nat String := fun st =>
  let i := nameIdx st
  ((sys.steps[i]!).map fun (l, t) => (l, name t), sys.label[i]!)

/-! ## Properties -/

def a (i : Nat) : Formula Nat := .atom i

def properties : List (String × Formula Nat) := [
  ("GF tk -> F a1", .implies (.always (.eventually (a 3))) (.eventually (a 1))),
  ("FG tk -> F a1 (crossing)", .implies (.eventually (.always (a 3))) (.eventually (a 1))),
  ("SF(a0, tk) -> GF a1",
    .implies (.implies (.always (.eventually (a 0))) (.always (.eventually (a 3))))
      (.always (.eventually (a 1)))),
  ("WF(a0, tk) -> G(a2 -> F a1)",
    .implies (.implies (.eventually (.always (a 0))) (.always (.eventually (a 3))))
      (.always (.implies (a 2) (.eventually (a 1))))),
  ("G(a0 -> F a1)", .always (.implies (a 0) (.eventually (a 1)))),
  ("SF(a0, tk) & WF(a2, tk) -> FG !a0",
    .implies (.and (.implies (.always (.eventually (a 0))) (.always (.eventually (a 3))))
        (.implies (.eventually (.always (a 2))) (.always (.eventually (a 3)))))
      (.eventually (.always (.not (a 0))))),
  ("(GF a0 | FG a1) -> F a2",
    .implies (.or (.always (.eventually (a 0))) (.eventually (.always (a 1)))) (.eventually (a 2))),
  ("FG a1 -> GF a2", .implies (.eventually (.always (a 1))) (.always (.eventually (a 2)))),
  ("(FG a1 | GF a2) -> GF a0",
    .implies (.or (.eventually (.always (a 1))) (.always (.eventually (a 2)))) (.always (.eventually (a 0)))),
  ("GF tk -> G(a0 -> F(a1 & a2))",
    .implies (.always (.eventually (a 3)))
      (.always (.implies (a 0) (.eventually (.and (a 1) (a 2))))))
]

def isTk (x : Nat) : Bool := x == 3

/-! ## The comparison -/

/-- Is `(stem, loop)` a lasso of the system: the stem starts at an initial state, every step of stem and cycle is
a system step, and the cycle closes. -/
def realLasso (sys : Sys) (init : List String) (stem loop : List (String × Nat)) : Bool :=
  let succ (x : String) : Array String := (LSys.totalizeAt (sys.stepFn x).1 x).map (·.2)
  let ss := stem.map Prod.fst
  let cyc := loop.tail.map Prod.fst
  !stem.isEmpty && !cyc.isEmpty && init.contains (ss.headD "") &&
    (ss.zip ss.tail).all (fun (x, y) => (succ x).contains y) &&
    cycleRespectsEdges succ cyc && stem.getLast? == loop.head?

structure Tally where
  cases : Nat := 0
  empty : Nat := 0
  nonEmpty : Nat := 0
  crossing : Nat := 0
  mismatches : List String := []
  calls : Nat := 0
  states : Nat := 0

def run (systems : Nat) : IO Tally := do
  let mut seed := 20261108
  let mut t : Tally := {}
  for k in [:systems] do
    let (nRaw, s') := draws seed 10 1
    seed := s'
    let n := nRaw.headD 0 + 3
    let (sys, s') := genSys seed n
    seed := s'
    let init := [name 0]
    let step := sys.stepFn
    for (pname, φ) in properties do
      t := { t with cases := t.cases + 1 }
      let shipped := modelCheckFairRoutedOfStep φ init step isTk
      let interned := InternNat.checkFair φ init step isTk
      let tag := s!"system {k} (n = {n}), {pname}"
      if InternNat.pruneApplicableNat isTk φ then
        -- the core answers prune-routed properties itself
        let (ids, tbl) := init.foldl (init := (#[], InternNat.IdTable.empty)) fun (acc, tb) s =>
          let (i, tb) := tb.intern s
          (acc.push i, tb)
        let (o, tbl, calls) := InternNat.checkNat (InternNat.internSys step) φ ids.toList tbl
        t := { t with calls := t.calls + calls, states := t.states + tbl.states.size }
        if let .fallback := o then
          t := { t with mismatches := s!"{tag}: the core fell back" :: t.mismatches }
      else
        t := { t with crossing := t.crossing + 1 }
      match shipped, interned with
      | .empty n1, .empty n2 =>
        t := { t with empty := t.empty + 1 }
        if n1 != n2 then
          t := { t with mismatches := s!"{tag}: explored {n1} shipped, {n2} interned" :: t.mismatches }
      | .nonEmpty _ _, .nonEmpty stem loop =>
        t := { t with nonEmpty := t.nonEmpty + 1 }
        unless realLasso sys init stem loop do
          t := { t with mismatches := s!"{tag}: interned lasso is not a lasso of the system" :: t.mismatches }
      | .empty _, .nonEmpty _ _ =>
        t := { t with mismatches := s!"{tag}: shipped empty, interned nonEmpty" :: t.mismatches }
      | .nonEmpty _ _, .empty _ =>
        t := { t with mismatches := s!"{tag}: shipped nonEmpty, interned empty" :: t.mismatches }
  return t

def report : IO Unit :=
  verdict "InternNat.checkFair agrees with modelCheckFairRoutedOfStep" do
    let t ← run 300
    IO.println s!"  {t.cases} cases: {t.empty} empty, {t.nonEmpty} nonEmpty, {t.crossing} crossing-routed; \
      {t.calls} callback runs for {t.states} interned states"
    for m in t.mismatches.reverse.take 20 do
      IO.println s!"  mismatch: {m}"
    let ok ← check s!"{t.mismatches.length} mismatches" t.mismatches.isEmpty
    return [ok]

#eval report

end Lasso.Tests.InternNat
