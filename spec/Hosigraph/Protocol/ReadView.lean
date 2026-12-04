module

public import Veil

/-!
# V1: reading the past from another process (Veil)

khana-rkt-main, "Reading the past from another process": a reader that is not the writer reads the past in four
steps, while the writer goes on.

1. read the manifest: its `sealedSeq` S (the chunks hold seqs 1..S);
2. take a khana snapshot, and read its `folded` F;
3. read the tail, keeping the records with S < seq ≤ F.  If it does not hold every record S + 1 .. F (it is
   empty, starts past S + 1, or ends before F), a seal happened since step 1: start again (the model looks at the
   seal itself: `sealed = rS`);
4. read the chunks of that manifest, keeping seq ≤ F.

The writer meanwhile appends (a record in the tail, not yet folded), folds (the khana commits one more record:
F grows), cuts back a refused record (only one past F, still in the tail), and seals (the oldest records
of the tail become chunks: S grows; it may pass F, after an uncertain write).  Seqs are numbers; the log holds 1..next−1.

What a finished read holds is recorded as three numbers: the chunks gave 1..`gotChunks`, the tail gave
`gotTailFrom`+1..`gotTailTo`.  The promise (`one_cut`): a finished read holds exactly 1..F, the cut of the khana
it took, with no gap and nothing past it.  Without the restart in step 3 (`ReadViewNoRetry` below) a seal between
steps 1 and 3 leaves a gap: a `sat trace` finds one.
-/

veil module ReadView

immutable individual maxSeq : Nat

-- the writer's world
individual next : Nat          -- the next seq: the log holds 1 .. next - 1
individual folded : Nat        -- F: the khana has folded 1 .. folded
individual sealed : Nat        -- S: the chunks hold 1 .. sealed; the tail holds sealed + 1 .. next - 1

-- one reader in another process
individual pc : Nat            -- 0 idle, 1 has the manifest, 2 has the snapshot, 3 done
individual rS : Nat            -- the manifest's S
individual rF : Nat            -- the snapshot's F
individual gotChunks : Nat     -- the chunks gave 1 .. gotChunks
individual gotTailFrom : Nat   -- the tail gave gotTailFrom + 1 .. gotTailTo
individual gotTailTo : Nat

#gen_state

after_init {
  next := 1
  folded := 0
  sealed := 0
  pc := 0
  rS := 0
  rF := 0
  gotChunks := 0
  gotTailFrom := 0
  gotTailTo := 0
}

/- The writer appends a record to the tail (a write, or an uncertain one: not folded yet). -/
action append {
  require next ≤ maxSeq
  next := next + 1
}

/- The khana commits the next record, and its `folded` with it. -/
action fold {
  require folded + 1 < next
  folded := folded + 1
}

/- A refused record is cut back out of the tail: only the last one, past `folded` and past the chunks. -/
action cut {
  require folded + 1 < next
  require sealed + 1 < next
  next := next - 1
}

/- A seal: the oldest record of the tail becomes a chunk (a seal of many records is several of these). -/
action sealTail {
  require sealed + 1 < next
  sealed := sealed + 1
}

/- Step 1: the manifest. -/
action readManifest {
  require pc = 0
  rS := sealed
  pc := 1
}

/- Step 2: a khana snapshot. -/
action readSnapshot {
  require pc = 1
  rF := folded
  pc := 2
}

/- Steps 3 and 4: the tail, from `sealed + 1`, then the chunks of the manifest; start again after a seal. -/
action readTailAndChunks {
  require pc = 2
  if sealed = rS then
    gotTailFrom := rS
    gotTailTo := (if rF ≤ next - 1 then rF else next - 1)
    gotChunks := (if rS ≤ rF then rS else rF)
    pc := 3
  else
    pc := 0
}

/- The reader lets the result go, and may read again. -/
action finish {
  require pc = 3
  pc := 0
}

invariant [next_pos] 1 ≤ next
invariant [folded_lt_next] folded < next
invariant [sealed_lt_next] sealed < next
invariant [pc_le] pc ≤ 3
invariant [manifest_le] pc ≥ 1 → rS ≤ sealed
invariant [snapshot_le] pc ≥ 2 → rF ≤ folded
invariant [result_tail] pc = 3 → gotTailFrom = rS ∧ gotTailTo = rF
invariant [result_chunks] pc = 3 → gotChunks = (if rS ≤ rF then rS else rF)

/- A finished read holds exactly 1 .. F: the chunks and the tail meet, and the tail ends at F. -/
safety [one_cut] pc = 3 → gotTailTo = rF ∧ gotChunks ≤ rF ∧ (gotChunks = rF ∨ gotTailFrom ≤ gotChunks)

set_option veil.smt.trust false
#gen_spec

#model_check { } { maxSeq := 4 }

/- The reader can finish while the writer seals and folds past it. -/
sat trace [read_finishes_after_a_seal] {
  any 6 actions
  assert (pc = 3 ∧ rF ≥ 1 ∧ sealed ≥ 1)
}

#check_invariants

end ReadView

/-! The same reader without the restart in step 3: a seal between the manifest and the tail leaves a gap. -/

veil module ReadViewNoRetry

immutable individual maxSeq : Nat

individual next : Nat
individual folded : Nat
individual sealed : Nat
individual pc : Nat
individual rS : Nat
individual rF : Nat
individual gotChunks : Nat
individual gotTailFrom : Nat
individual gotTailTo : Nat

#gen_state

after_init {
  next := 1
  folded := 0
  sealed := 0
  pc := 0
  rS := 0
  rF := 0
  gotChunks := 0
  gotTailFrom := 0
  gotTailTo := 0
}

action append {
  require next ≤ maxSeq
  next := next + 1
}

action fold {
  require folded + 1 < next
  folded := folded + 1
}

action sealTail {
  require sealed + 1 < next
  sealed := sealed + 1
}

action readManifest {
  require pc = 0
  rS := sealed
  pc := 1
}

action readSnapshot {
  require pc = 1
  rF := folded
  pc := 2
}

/- The tail as it is now (from `sealed + 1`), the chunks as the manifest said (up to `rS`); no check. -/
action readTailAndChunks {
  require pc = 2
  gotTailFrom := (if rS ≤ sealed then sealed else rS)
  gotTailTo := (if rF ≤ next - 1 then rF else next - 1)
  gotChunks := (if rS ≤ rF then rS else rF)
  pc := 3
}

#gen_spec

/- A gap: records sealed after the manifest are in neither the manifest's chunks nor the tail. -/
sat trace [gap_without_restart] {
  any 8 actions
  assert (pc = 3 ∧ gotChunks < gotTailFrom ∧ gotChunks < rF)
}

end ReadViewNoRetry
