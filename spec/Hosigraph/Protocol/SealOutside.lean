module

public import Veil

/-!
# V3: sealing outside the events lock (Veil)

TODO, "Seal outside the lock": build the chunks for the events up to a seq without the events lock; take the lock
only to swap the manifest and drop that part of the tail.  While the chunk is built, the writer goes on: it
appends, folds, cuts back a refused record (one past `folded`; its seq is used again by the next append, with
other content), and an erase rewrites the files and moves the generation.

The sealer copies the tail up to a seq, then, under the lock, installs the copy as a chunk.  `chunksOk` (ghost)
says that every chunk holds what the log holds at its seqs; `copyStale` (ghost) that a record the copy holds
has changed in the log since it was copied.

The design checked here (`SealOutside`): copy only up to `folded` (no record at or below it is ever cut back),
and install only if the generation has not moved (no erase since the copy); otherwise drop the copy.
`chunks_ok`: the chunks always hold the log.  Each part is needed:

* `SealPastFolded`: copying up to the end of the tail, a refused record is cut back and its seq used again
  before the install: the chunk keeps the refused record (`stale_chunk_after_cut`).
* `SealNoGenCheck`: installing without looking at the generation, an erase between the copy and the install
  puts erased records back into the chunks (`stale_chunk_after_erase`).

With refusals checked before the log (Design/Check), nothing is ever cut back, and that reason for the first
condition goes.  Another stays, which this model does not have (it has no fsync): `folded` is also at most what is
fsynced (Protocol/Crash, `kh_le_dur`), so a copy up to `folded` holds only durable records.  A copy past it could
install a record in a chunk that a crash then takes from the log.  So the bound stays (or becomes "up to what is
fsynced", a choice of its own), even with refusals checked first.
-/

veil module SealOutside

immutable individual maxSeq : Nat

individual next : Nat          -- the log holds 1 .. next - 1
individual folded : Nat
individual sealed : Nat        -- chunks hold 1 .. sealed
individual gen : Nat           -- moved by an erase

individual building : Bool     -- the sealer holds a copy
individual cFrom : Nat         -- the copy holds cFrom + 1 .. cTo
individual cTo : Nat
individual cGen : Nat          -- the generation when the copy was taken
individual copyStale : Bool    -- ghost: a record of the copy changed in the log since
individual chunksOk : Bool     -- ghost: the chunks hold what the log holds

#gen_state

after_init {
  next := 1
  folded := 0
  sealed := 0
  gen := 0
  building := false
  cFrom := 0
  cTo := 0
  cGen := 0
  copyStale := false
  chunksOk := true
}

action append {
  require next ≤ maxSeq
  next := next + 1
}

action fold {
  require folded + 1 < next
  folded := folded + 1
}

-- A refused record is cut back: the last one, past `folded` and past the chunks.
action cut {
  require folded + 1 < next
  require sealed + 1 < next
  if building ∧ next - 1 ≤ cTo then
    copyStale := true
  next := next - 1
}

-- An erase rewrites the chunks and the tail (so the chunks stay right) and moves the generation.
action erase {
  require gen < 2
  gen := gen + 1
  if building then
    copyStale := true
}

-- Outside the lock: copy the tail from the chunks' end up to `folded`.
action copy {
  require ¬ building
  require sealed < folded
  building := true
  cFrom := sealed
  cTo := folded
  cGen := gen
  copyStale := false
}

-- Under the lock: install the copy if no erase happened since; otherwise drop it.
action install {
  require building
  if gen = cGen then
    chunksOk := chunksOk ∧ ¬ copyStale
    sealed := cTo
  building := false
}

invariant [next_pos] 1 ≤ next
invariant [folded_lt_next] folded < next
invariant [sealed_le_folded] sealed ≤ folded
invariant [copy_from] building → cFrom = sealed
invariant [copy_to] building → cTo ≤ folded
invariant [copy_gen] building → cGen ≤ gen
invariant [stale_only_after_erase] building ∧ gen = cGen → ¬ copyStale
safety [chunks_ok] chunksOk

set_option veil.smt.trust false
#gen_spec

#model_check { } { maxSeq := 4 }

sat trace [a_seal_installs] {
  any 6 actions
  assert (sealed ≥ 1 ∧ chunksOk)
}

#check_invariants

end SealOutside

veil module SealPastFolded

immutable individual maxSeq : Nat

individual next : Nat
individual folded : Nat
individual sealed : Nat
individual gen : Nat
individual building : Bool
individual cFrom : Nat
individual cTo : Nat
individual cGen : Nat
individual copyStale : Bool
individual chunksOk : Bool

#gen_state

after_init {
  next := 1
  folded := 0
  sealed := 0
  gen := 0
  building := false
  cFrom := 0
  cTo := 0
  cGen := 0
  copyStale := false
  chunksOk := true
}

action append {
  require next ≤ maxSeq
  next := next + 1
}

action fold {
  require folded + 1 < next
  folded := folded + 1
}

action cut {
  require folded + 1 < next
  require sealed + 1 < next
  if building ∧ next - 1 ≤ cTo then
    copyStale := true
  next := next - 1
}

-- The copy goes to the end of the tail, past `folded`.
action copy {
  require ¬ building
  require sealed + 1 < next
  building := true
  cFrom := sealed
  cTo := next - 1
  cGen := gen
  copyStale := false
}

action install {
  require building
  require cTo < next
  if gen = cGen then
    chunksOk := chunksOk ∧ ¬ copyStale
    sealed := cTo
  building := false
}

#gen_spec

sat trace [stale_chunk_after_cut] {
  any 7 actions
  assert (¬ chunksOk)
}

end SealPastFolded

veil module SealNoGenCheck

immutable individual maxSeq : Nat

individual next : Nat
individual folded : Nat
individual sealed : Nat
individual gen : Nat
individual building : Bool
individual cFrom : Nat
individual cTo : Nat
individual cGen : Nat
individual copyStale : Bool
individual chunksOk : Bool

#gen_state

after_init {
  next := 1
  folded := 0
  sealed := 0
  gen := 0
  building := false
  cFrom := 0
  cTo := 0
  cGen := 0
  copyStale := false
  chunksOk := true
}

action append {
  require next ≤ maxSeq
  next := next + 1
}

action fold {
  require folded + 1 < next
  folded := folded + 1
}

action erase {
  require gen < 2
  gen := gen + 1
  if building then
    copyStale := true
}

action copy {
  require ¬ building
  require sealed < folded
  building := true
  cFrom := sealed
  cTo := folded
  cGen := gen
  copyStale := false
}

-- Installed whatever happened since the copy.
action install {
  require building
  chunksOk := chunksOk ∧ ¬ copyStale
  sealed := cTo
  building := false
}

#gen_spec

sat trace [stale_chunk_after_erase] {
  any 5 actions
  assert (¬ chunksOk)
}

end SealNoGenCheck
