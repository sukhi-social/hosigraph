module

/-
  Experimental: `modelCheckFairRoutedOfStep` with the prune run over system-state ids. A shipped search takes the system
  state type through instance arguments, so every caller compiles its own copy of the pipeline. Here the search is
  compiled once, at atoms `Nat`, and a caller specializes only the id table.

  Defines:
  - `IdSys`: a system over ids, behind a table the core does not look into
  - `dfsGoM`, `dfsFromRootM`, `genericDFSGoM`, `streettRunM`, `candidateRunM`, `pruneLoopM`: the shipped `…P` drivers
    with the table threaded through `expand`
  - `checkSplit`, `checkBranches`, `check`: `modelCheckUnderFairnessDisjunctiveHoistOfStep` over ids
  - `checkNat`, `pruneApplicableNat`: the same at atoms `Nat`, compiled once
  - `IdTable`, `internSys`: interning system states, and the system over ids that results
  - `checkFair`: the entry point. It reads a counterexample back through the table and leaves anything else to the
    shipped route, behind `@[noinline, nospecialize]` barriers

  Proves, in `InternNat/Correct.lean`:
  - `checkFair_empty_unsat`: (Soundness) an `.empty` result means every run of `sys` satisfies `φ`
  - `checkFair_nonEmpty_sat`: (Completeness) a `.nonEmpty` result yields a run of `sys` violating `φ`

  Sections:
  - The drivers, with a state threaded through `expand`
  - The core over ids
  - The thin part: the only code a caller specializes
-/

public import Lasso.ModelCheck
import all Lasso.Fairness.StreettOptsProduct

public section

namespace Lasso.InternNat

/-- A product state with its system state replaced by an id: `(id, automaton state)`. -/
abbrev Vertex := Nat × Nat

/-- A system over ids, behind a table `τ` the core does not look into. A structure, not a class: an instance argument
would be a specialization key, and every caller would specialize the core again. -/
structure IdSys (α : Type u) (τ : Type v) [BEq α] [Hashable α] where
  /-- Return the outgoing labelled steps and state atoms of state `i`.
  Register any new target states and return the updated table.
  Targets in the returned steps are represented by their ids. -/
  step : τ → Nat → (Array (LStep α Nat) × Std.HashSet α) × τ
  /-- Return the outgoing labelled steps and state atoms of state `i` without updating the table.
  Use existing ids for registered targets and a sentinel id for unregistered targets.
  The sentinel does not identify any registered state. -/
  peek : τ → Nat → Array (LStep α Nat) × Std.HashSet α

/-! ## The drivers, with a state threaded through `expand` -/

section Drivers

variable {State : Type u} {L : Type w} [BEq State] [Hashable State] {μ : Type x}

/-- An expansion whose marks line up with its successors. `dfsGoP` reads `succMarks[idx]` for every
`idx < succ.size` and relies on this without stating it; here it is part of the type, so the read needs no
bounds check. -/
abbrev Expansion (State : Type u) :=
  {e : Array State × Array (Std.HashSet Nat) × Array Nat // e.2.1.size = e.1.size}

/-- A DFS frame of the shipped driver, with its marks lined up with its successors. -/
abbrev Frame (State : Type u) (Position : Type w) :=
  {s : DFSStep State Position // s.succMarks.size = s.succ.size}

omit [BEq State] [Hashable State] in
/-- `filterExpand` keeps successors and marks lined up, whatever it is given. -/
theorem filterExpand_aligned (e : Array State × Array (Std.HashSet Nat) × Array Nat) (p : State → Bool) :
    (filterExpand e p).2.1.size = (filterExpand e p).1.size := by
  simp [filterExpand]

/-- `dfsGoP`, with `expand` threading `μ`, the frames carrying their alignment, and divergence left to the
caller. -/
@[expose] def dfsGoM (ops : DFSOpsP State) (succs : State → Array State)
    (edgeMarks : State → State → Std.HashSet Nat) (expand : μ → State → Expansion State × μ) :
    μ → ops.Aux → List (Frame State ops.Position) →
      Option (Option (State × List State) × ops.Aux × μ)
  | m, aux, [] => some (none, aux, m)
  | m, aux, ⟨step, hs⟩ :: rest =>
    if h : step.idx < step.succ.size then
      let d := step.succ[step.idx]
      let marks := step.succMarks[step.idx]'(by omega)
      let dfs' : List (Frame State ops.Position) := ⟨{ step with idx := step.idx + 1 }, hs⟩ :: rest
      match ops.getStatus aux d with
      | .dead => dfsGoM ops succs edgeMarks expand m aux dfs'
      | .live dpos =>
        let (aux', found) := ops.update aux marks dpos
        if found then
          let stem := (dfs'.map (·.1.state)).reverse
          some (some (step.state, stem), aux', m)
        else dfsGoM ops succs edgeMarks expand m aux' dfs'
      | .unknown =>
        let (aux', pos') := ops.push aux d marks
        let (⟨e, he⟩, m) := expand m d
        let newStep : Frame State ops.Position :=
          ⟨{ state := d, pos := pos', acc := marksToBitmask marks, succ := e.1,
             succMarks := e.2.1, succOpts := e.2.2, idx := 0 }, he⟩
        dfsGoM ops succs edgeMarks expand m aux' (newStep :: dfs')
    else
      let (aux', found) := ops.pop succs edgeMarks aux step
      match found with
      | true => some (some (step.state, ((⟨step, hs⟩ :: rest).map (·.1.state)).reverse), aux', m)
      | false => dfsGoM ops succs edgeMarks expand m aux' rest
partial_fixpoint

/-- `dfsFromRootP`, threading `μ`. -/
def dfsFromRootM (ops : DFSOpsP State) (succs : State → Array State)
    (edgeMarks : State → State → Std.HashSet Nat) (expand : μ → State → Expansion State × μ)
    (m : μ) (aux : ops.Aux) (q0 : State) : Option (Option (State × List State) × ops.Aux × μ) :=
  let (aux', pos') := ops.push aux q0 (Std.HashSet.emptyWithCapacity 0)
  let (⟨e, he⟩, m) := expand m q0
  let step : Frame State ops.Position :=
    ⟨{ state := q0, pos := pos', acc := 0, succ := e.1,
       succMarks := e.2.1, succOpts := e.2.2, idx := 0 }, he⟩
  dfsGoM ops succs edgeMarks expand m aux' [step]

/-- `genericDFSGoP`, threading `μ`. -/
def genericDFSGoM (ops : DFSOpsP State) (succs : State → Array State)
    (edgeMarks : State → State → Std.HashSet Nat) (expand : μ → State → Expansion State × μ) :
    List State → μ → ops.Aux → Option (Option (State × List State) × ops.Aux × μ)
  | [], m, aux => some (none, aux, m)
  | q :: rest, m, aux =>
    match ops.getStatus aux q with
    | .unknown =>
      match dfsFromRootM ops succs edgeMarks expand m aux q with
      | some (none, aux', m) => genericDFSGoM ops succs edgeMarks expand rest m aux'
      | r => r
    | .dead | .live _ => genericDFSGoM ops succs edgeMarks expand rest m aux

variable [Inhabited State] [LawfulBEq State] [LawfulHashable State]

/-- `streettRunP`, threading `μ`. -/
def streettRunM (cs : CompiledSpec State L) (curRegions : Nat) (expand : μ → State → Expansion State × μ)
    (initialStates : List State) (m : μ) :
    Option (Option (State × List State) × StreettAuxF State × μ) :=
  genericDFSGoM (streettOpsP cs curRegions) (fun _ => #[]) (fun _ _ => Std.HashSet.emptyWithCapacity 0)
    expand initialStates m (streettOpsP cs curRegions).initAux

/-- `candidateRunP`, threading `μ`. -/
def candidateRunM (cs : CompiledSpec State L)
    (regionExpand : μ → (L → Bool) → State → (Array State × Array (Std.HashSet Nat) × Array Nat) × μ)
    (c : Candidate State) (m : μ) : Option (Option (State × List State) × StreettAuxF State × μ) :=
  streettRunM (cs.atBits c.regions) c.regions
    (fun m s =>
      let (e, m) := regionExpand m (c.region cs) s
      (⟨filterExpand e c.states.contains, filterExpand_aligned _ _⟩, m))
    c.states.toList m

/-- `pruneLoopP`, threading `μ`. -/
@[expose] def pruneLoopM (cs : CompiledSpec State L)
    (regionExpand : μ → (L → Bool) → State → (Array State × Array (Std.HashSet Nat) × Array Nat) × μ) :
    Nat → List (Candidate State) → μ →
      Option (Option (State × Array State × Array (Array State) × Array Nat × Candidate State) × Nat × μ)
  | explored, [], m => some (none, explored, m)
  | explored, c :: rest, m =>
    match candidateRunM cs regionExpand c m with
    | none => none
    | some (found?, aux, m) =>
      let explored' := explored + aux.live.size + aux.dead.size
      match found? with
      | some (anchor, _) =>
        some (some (anchor, aux.witness, aux.witnessSuccs, aux.witnessOpts, c), explored', m)
      | none => pruneLoopM cs regionExpand explored' (aux.pending.toList ++ rest) m
partial_fixpoint

end Drivers

/-! ## The core over ids -/

section Core

variable {α : Type u} {τ : Type v} [BEq α] [Hashable α]

/-- What the core threads through a check: the id table, opaque here, and the number of callback runs. -/
structure St (τ : Type v) where
  table : τ
  calls : Nat

/-- The steps out of id `i`, every target interned. Not kept: the callback runs once per product state expanded,
as in the shipped route. -/
def St.load (sys : IdSys α τ) (st : St τ) (i : Nat) : (Array (LStep α Nat) × Std.HashSet α) × St τ :=
  let ⟨table, calls⟩ := st
  let (r, table) := sys.step table i
  (r, ⟨table, calls + 1⟩)

/-- The system over ids that the table fixes, for rebuilding a counterexample: the callback again, each target
looked up, none interned. Reconstruction stays inside the explored part, whose targets are all interned. -/
def St.snapshot (sys : IdSys α τ) (st : St τ) : LSys.StepFn α Nat := sys.peek st.table

/-- The shipped fused expansion lines its marks up with its successors. -/
theorem fusedExpandWithOpts_aligned {SysState : Type v} [BEq SysState] [Hashable SysState] (tgba : TGBA α)
    (cs : CompiledSpec (SysState × Nat) (Std.HashSet α)) (q : Nat) (base : Std.HashSet α)
    (steps : Array (LStep α SysState)) :
    (TGBAProduct.fusedExpandWithOpts tgba cs q base steps).2.1.size
      = (TGBAProduct.fusedExpandWithOpts tgba cs q base steps).1.size := by
  simp [TGBAProduct.fusedExpandWithOpts]

/-- The shipped expansion lines its marks up with its successors. -/
theorem expandWithOptsOfStep_aligned {SysState : Type v} [BEq SysState] [Hashable SysState] (tgba : TGBA α)
    (sysStep : LSys.StepFn α SysState) (cs : CompiledSpec (SysState × Nat) (Std.HashSet α))
    (p : SysState × Nat) :
    (TGBAProduct.expandWithOptsOfStep tgba sysStep cs p).2.1.size
      = (TGBAProduct.expandWithOptsOfStep tgba sysStep cs p).1.size := by
  unfold TGBAProduct.expandWithOptsOfStep
  dsimp only
  split
  · simp
  · exact fusedExpandWithOpts_aligned ..

/-- The shipped `expandWithOptsOfStep`, on the step just taken. -/
def expand (sys : IdSys α τ) (tgba : TGBA α) (cs : CompiledSpec Vertex (Std.HashSet α)) (st : St τ)
    (p : Vertex) : Expansion Vertex × St τ :=
  let (r, st) := st.load sys p.1
  (⟨TGBAProduct.expandWithOptsOfStep tgba (fun _ => r) cs p, expandWithOptsOfStep_aligned ..⟩, st)

/-- The shipped `keptExpandWithOptsOfStep`, on the step just taken. -/
def keptExpand (sys : IdSys α τ) (tgba : TGBA α) (cs : CompiledSpec Vertex (Std.HashSet α)) (st : St τ)
    (keep : Std.HashSet α → Bool) (p : Vertex) :
    (Array Vertex × Array (Std.HashSet Nat) × Array Nat) × St τ :=
  let (r, st) := st.load sys p.1
  (TGBAProduct.keptExpandWithOptsOfStep tgba (fun _ => r) cs keep p, st)

/-- What a check reports: no counterexample, one over ids, or nothing to report (a search diverged, or a find
failed to rebuild), in which case the caller runs the shipped route. -/
inductive Outcome where
  | empty (explored : Nat)
  | found (stem loop : List Vertex)
  | fallback

/-- One branch: `modelCheckPruneSplitOfStep` and `streettCheckP` over ids. The search runs with a spec compiled
over a placeholder system, whose system-dependent fields it never reads; reconstruction compiles the spec over the
snapshot. -/
def checkSplit (sys : IdSys α τ) (kept : Formula α) (dss : List (List (NNF.FairDisjunct α)))
    (initial : List Nat) (st : St τ) : Outcome × St τ :=
  match ltl3ba (kept.toNNF false) with
  | none => (.empty 0, st)
  | some tgba =>
    let cs := CompiledSpec.of (streettRSpecOfStep tgba (fun _ : Nat => (#[], ∅)) dss)
    let init := TGBAProduct.initialStates tgba initial
    match streettRunM cs 0 (expand sys tgba cs) init st with
    | none => (.fallback, st)
    | some (some (anchor, stem), aux, st) =>
      let snap := st.snapshot sys
      let csR := CompiledSpec.of (streettRSpecOfStep tgba snap dss)
      let succs := TGBAProduct.getSuccessorsOfStep tgba snap
      match buildResult csR (memoGraph (witnessMemo aux.witness aux.witnessSuccs) succs) succs
          (csR.spec.regionMarks csR.restrict) init aux.witness aux.witnessOpts anchor stem
          (aux.live.size + aux.dead.size) with
      | .nonEmpty stem loop => (.found stem loop, st)
      | .empty _ => (.fallback, st)
    | some (none, aux, st) =>
      match pruneLoopM cs (fun st keep p => keptExpand sys tgba cs st keep p)
          (aux.live.size + aux.dead.size) aux.pending.toList st with
      | none => (.fallback, st)
      | some (none, n, st) => (.empty n, st)
      | some (some (anchor, wit, ws, wopts, C), n, st) =>
        let snap := st.snapshot sys
        let csR := CompiledSpec.of (streettRSpecOfStep tgba snap dss)
        let succs := TGBAProduct.getSuccessorsOfStep tgba snap
        match buildResult (csR.atBits C.regions) (memoGraph (witnessMemo wit ws) (C.graph csR csR.spec))
            succs (csR.spec.regionMarks (C.region csR)) init wit wopts anchor
            ((bfsFindPath aux.dead succs init (· == anchor)).getD [anchor]) n with
        | .nonEmpty stem loop => (.found stem loop, st)
        | .empty _ => (.fallback, st)

/-- The branches in order, as `firstNonEmpty`: the first counterexample is the answer, otherwise the explored
counts add up. All branches share one table. -/
def checkBranches (sys : IdSys α τ) (dss : List (List (NNF.FairDisjunct α))) (initial : List Nat) :
    List (List (List (NNF.FairDisjunct α)) × List (NNF α)) → Nat → St τ → Outcome × St τ
  | [], explored, st => (.empty explored, st)
  | b :: bs, explored, st =>
    match checkSplit sys (keptProperty b.2) (dss ++ b.1) initial st with
    | (.empty n, st) => checkBranches sys dss initial bs (explored + n) st
    | r => r

variable [DecidableEq α]

/-- `modelCheckUnderFairnessDisjunctiveHoistOfStep` over ids. Returns the final table and the number of callback
runs. -/
def check (sys : IdSys α τ) (φ : Formula α) (initial : List Nat) (table : τ) : Outcome × τ × Nat :=
  let split := hoistFairness (φ.toNNF false).splitConj
  let rehoisted := rehoist split.2
  let (o, st) := checkBranches sys (split.1 ++ rehoisted.1) initial (branches rehoisted.2) 0
    ⟨table, 0⟩
  (o, st.table, st.calls)

end Core

/-- `check` at atoms `Nat`. No instance argument is left, so this is compiled once, here, and a caller only
calls it. -/
@[noinline] def checkNat {τ : Type v} (sys : IdSys Nat τ) (φ : Formula Nat) (initial : List Nat) (table : τ) :
    Outcome × τ × Nat :=
  check sys φ initial table

/-- `pruneApplicable` at atoms `Nat`, compiled once for the same reason. -/
@[noinline] def pruneApplicableNat (edgeAtom : Nat → Bool) (φ : Formula Nat) : Bool :=
  pruneApplicable edgeAtom φ

/-! ## The thin part: the only code a caller specializes -/

section Interning

variable {σ : Type v} [BEq σ] [Hashable σ]

/-- System states and their ids. Ids are dense: the `n`-th state interned gets id `n`. -/
structure IdTable (σ : Type v) [BEq σ] [Hashable σ] where
  ids : Std.HashMap σ Nat
  states : Array σ

def IdTable.empty : IdTable σ := ⟨Std.HashMap.emptyWithCapacity, #[]⟩

/-- The id of `s`, giving it the next fresh id if it has none. -/
def IdTable.intern (t : IdTable σ) (s : σ) : Nat × IdTable σ :=
  let ⟨ids, states⟩ := t
  let (found, ids) := ids.getThenInsertIfNew? s states.size
  match found with
  | some i => (i, ⟨ids, states⟩)
  | none => (states.size, ⟨ids, states.push s⟩)

/-- Back from an id vertex to a product state. `none` only for an id the table never handed out, which the core
never reports. -/
def IdTable.decode? (t : IdTable σ) (p : Vertex) : Option (σ × Nat) :=
  if h : p.1 < t.states.size then some (t.states[p.1], p.2) else none

/-- The system over ids that `sysStep` induces: decode the id, take the step, intern every target. An id the
table never handed out has no steps; the core never asks for one, since every id it holds came from the table. -/
def internSys {α : Type u} [BEq α] [Hashable α] (sysStep : LSys.StepFn α σ) : IdSys α (IdTable σ) where
  step t i :=
    if h : i < t.states.size then
      let r := sysStep t.states[i]
      let (steps, t) := r.1.foldl (init := (Array.emptyWithCapacity r.1.size, t)) fun (acc, t) st =>
        let (j, t) := t.intern st.2
        (acc.push (st.1, j), t)
      ((steps, r.2), t)
    else ((#[], ∅), t)
  peek t i :=
    if h : i < t.states.size then
      let r := sysStep t.states[i]
      (r.1.map fun st => (st.1, t.ids.getD st.2 t.states.size), r.2)
    else (#[], ∅)

variable [Inhabited σ] [LawfulBEq σ]

/-- The shipped route, behind a barrier: compiled once here, never specialized by a caller. -/
@[noinline, nospecialize] def shippedRouted (φ : Formula Nat) (initial : List σ)
    (sysStep : LSys.StepFn Nat σ) (edgeAtom : Nat → Bool) : EmptinessResult (σ × Nat) :=
  modelCheckFairRoutedOfStep φ initial sysStep edgeAtom

/-- The crossing, behind a barrier: the route for properties the prune does not apply to. -/
@[noinline, nospecialize] def shippedCross (φ : Formula Nat) (initial : List σ)
    (sysStep : LSys.StepFn Nat σ) : EmptinessResult (σ × Nat) :=
  (modelCheckFairFNFCrossOfStep φ initial sysStep).map Prod.fst

/-- `modelCheckFairRoutedOfStep` at atoms `Nat`, with the prune run over ids. A counterexample is read back through
the table; anything the core cannot answer goes to the shipped route. -/
def checkFair (φ : Formula Nat) (initial : List σ) (sysStep : LSys.StepFn Nat σ) (edgeAtom : Nat → Bool) :
    EmptinessResult (σ × Nat) :=
  if pruneApplicableNat edgeAtom φ then
    let (ids, t) := initial.foldl (init := (#[], IdTable.empty)) fun (acc, t) s =>
      let (i, t) := t.intern s
      (acc.push i, t)
    match checkNat (internSys sysStep) φ ids.toList t with
    | (.empty n, _, _) => .empty n
    | (.found stem loop, t, _) =>
      match stem.mapM t.decode?, loop.mapM t.decode? with
      | some stem, some loop => .nonEmpty stem loop
      | _, _ => shippedRouted φ initial sysStep edgeAtom
    | (.fallback, _, _) => shippedRouted φ initial sysStep edgeAtom
  else shippedCross φ initial sysStep

end Interning

end Lasso.InternNat
