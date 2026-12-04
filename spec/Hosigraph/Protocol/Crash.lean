module

public import Veil

/-!
# V4: crash and reopen (Veil)

A write goes: checked on the caught-up khana, appended to the tail, fsynced, absorbed by the khana, acknowledged.
The khana is flushed to disk now and then.  A crash keeps the fsynced part of the tail and the khana as last
flushed; reopen rebuilds a khana that is ahead of the log, and either way catches up by folding before it serves
reads again.  Readers read the khana in memory.  `lost` (ghost): a crash took a write that a client was told about or a reader saw, so its seq
is used again for another write.

The design checked here (`Crash`): absorb only what is fsynced, acknowledge only what is fsynced, serve reads after
a reopen only once the khana has caught up.  `never_lost`; a read never misses an acknowledged write
(`reads_have_acked`, across crashes too); and the khana is never ahead of the log (`kh_le_log`), so reopen never
needs to rebuild (model check; invariants proved).  This is the durability half of Impl.Refine's bisimulation: a crash is one more internal step.

* `CrashParallel`: the khana absorbs a record before its fsync (absorb in parallel with the fsync, for latency):
  a reader sees a write, the process dies, the write is gone (`seen_then_lost`).  This is the read that Lib.
  Consistency's `weak_not_sequential` rules out of sequential consistency.  Reopen is still safe, by the rebuild
  (`kh_ahead_after_crash`: after a flush, the khana on disk can be ahead of the log).
* `CrashAckEarly`: `CrashParallel` (absorb before the fsync), and also acknowledged once absorbed, before the
  fsync: an acknowledged write is lost (`acked_then_lost`).  Taking the ack guard alone out of `Crash` would not
  do it: there `acked < khF ≤ durLen` still waits for the fsync.
* `CrashReadEarly`: `Crash`, with reads served while the khana catches up after a reopen: a read misses a write
  that was acknowledged before the crash (`stale_after_reopen`).
-/

veil module Crash

immutable individual maxSeq : Nat

individual logLen : Nat        -- the tail holds 1 .. logLen (in the page cache)
individual durLen : Nat        -- 1 .. durLen are fsynced
individual khF : Nat           -- the khana in memory has absorbed 1 .. khF
individual khDurF : Nat        -- the khana on disk has absorbed 1 .. khDurF
individual acked : Nat         -- writes 1 .. acked were acknowledged
individual seen : Nat          -- a reader has seen 1 .. seen
individual isOpen : Bool
individual crashed : Bool      -- ghost: a crash happened
individual lost : Bool         -- ghost: a crash took a write that was acknowledged or seen
individual catchingUp : Bool   -- reopened, the khana not yet caught up with the log: reads wait
individual lastRead : Nat      -- what the last read saw
individual stale : Bool        -- ghost: a read missed a write that was acknowledged

#gen_state

after_init {
  logLen := 0
  durLen := 0
  khF := 0
  khDurF := 0
  acked := 0
  seen := 0
  isOpen := true
  crashed := false
  lost := false
  catchingUp := false
  lastRead := 0
  stale := false
}

-- A write is checked on the caught-up khana, then appended to the tail.
action append {
  require isOpen
  require khF = logLen
  require logLen < maxSeq
  logLen := logLen + 1
}

action fsync {
  require isOpen
  durLen := logLen
}

-- The khana absorbs a record only once it is fsynced.
action fold {
  require isOpen
  require khF < durLen
  khF := khF + 1
}

action ack {
  require isOpen
  require acked < durLen
  require acked < khF
  acked := acked + 1
}

action flushKhana {
  require isOpen
  khDurF := khF
}

-- A reader reads the khana in memory, once it has caught up after a reopen.
action read {
  require isOpen
  require ¬ catchingUp
  lastRead := khF
  if khF < acked then
    stale := true
  if seen < khF then
    seen := khF
}

-- The process dies: what is not fsynced is gone, the khana is what was on disk.  The next append uses the
-- lost seqs again, with other content.
action crash {
  require isOpen
  if durLen < seen ∨ durLen < acked then
    lost := true
  logLen := durLen
  khF := khDurF
  isOpen := false
  crashed := true
}

-- Reopen: a khana ahead of the log is rebuilt; either way it catches up by folding before reads are served.
action reopen {
  require ¬ isOpen
  if logLen < khF then
    khF := 0
    khDurF := 0
  isOpen := true
  catchingUp := true
}

-- The khana has folded the whole surviving log: reads are served again.
action caughtUp {
  require isOpen
  require catchingUp
  require khF = logLen
  catchingUp := false
}

invariant [dur_le_log] durLen ≤ logLen
invariant [kh_le_dur] khF ≤ durLen
invariant [khdur_le_kh] khDurF ≤ khF
invariant [acked_le_dur] acked ≤ durLen
invariant [seen_le_dur] seen ≤ durLen
safety [kh_le_log] khF ≤ logLen
invariant [acked_le_kh] isOpen ∧ ¬ catchingUp → acked ≤ khF
safety [never_lost] ¬ lost
safety [reads_have_acked] ¬ stale

set_option veil.smt.trust false
#gen_spec

#model_check { } { maxSeq := 3 }

-- Acknowledged, then a crash before the khana was flushed; after reopen the record is folded again and read.
sat trace [acked_survives_crash] {
  append
  fsync
  fold
  ack
  assert (acked = 1 ∧ khDurF = 0)
  crash
  reopen
  fold
  caughtUp
  read
  assert (crashed ∧ lastRead ≥ 1 ∧ ¬ stale)
}

#check_invariants

end Crash

veil module CrashReadEarly

immutable individual maxSeq : Nat

individual logLen : Nat        -- the tail holds 1 .. logLen (in the page cache)
individual durLen : Nat        -- 1 .. durLen are fsynced
individual khF : Nat           -- the khana in memory has absorbed 1 .. khF
individual khDurF : Nat        -- the khana on disk has absorbed 1 .. khDurF
individual acked : Nat         -- writes 1 .. acked were acknowledged
individual seen : Nat          -- a reader has seen 1 .. seen
individual isOpen : Bool
individual crashed : Bool      -- ghost: a crash happened
individual lost : Bool         -- ghost: a crash took a write that was acknowledged or seen
individual catchingUp : Bool   -- reopened, the khana not yet caught up with the log: reads wait
individual lastRead : Nat      -- what the last read saw
individual stale : Bool        -- ghost: a read missed a write that was acknowledged

#gen_state

after_init {
  logLen := 0
  durLen := 0
  khF := 0
  khDurF := 0
  acked := 0
  seen := 0
  isOpen := true
  crashed := false
  lost := false
  catchingUp := false
  lastRead := 0
  stale := false
}

-- A write is checked on the caught-up khana, then appended to the tail.
action append {
  require isOpen
  require khF = logLen
  require logLen < maxSeq
  logLen := logLen + 1
}

action fsync {
  require isOpen
  durLen := logLen
}

-- The khana absorbs a record only once it is fsynced.
action fold {
  require isOpen
  require khF < durLen
  khF := khF + 1
}

action ack {
  require isOpen
  require acked < durLen
  require acked < khF
  acked := acked + 1
}

action flushKhana {
  require isOpen
  khDurF := khF
}

-- A reader reads the khana in memory, even while it catches up after a reopen.
action read {
  require isOpen
  lastRead := khF
  if khF < acked then
    stale := true
  if seen < khF then
    seen := khF
}

-- The process dies: what is not fsynced is gone, the khana is what was on disk.  The next append uses the
-- lost seqs again, with other content.
action crash {
  require isOpen
  if durLen < seen ∨ durLen < acked then
    lost := true
  logLen := durLen
  khF := khDurF
  isOpen := false
  crashed := true
}

-- Reopen: a khana ahead of the log is rebuilt; either way it catches up by folding before reads are served.
action reopen {
  require ¬ isOpen
  if logLen < khF then
    khF := 0
    khDurF := 0
  isOpen := true
  catchingUp := true
}

-- The khana has folded the whole surviving log: reads are served again.
action caughtUp {
  require isOpen
  require catchingUp
  require khF = logLen
  catchingUp := false
}

#gen_spec

sat trace [stale_after_reopen] {
  any 7 actions
  assert (stale)
}

end CrashReadEarly

veil module CrashParallel

immutable individual maxSeq : Nat

individual logLen : Nat        -- the tail holds 1 .. logLen (in the page cache)
individual durLen : Nat        -- 1 .. durLen are fsynced
individual khF : Nat           -- the khana in memory has absorbed 1 .. khF
individual khDurF : Nat        -- the khana on disk has absorbed 1 .. khDurF
individual acked : Nat         -- writes 1 .. acked were acknowledged
individual seen : Nat          -- a reader has seen 1 .. seen
individual isOpen : Bool
individual crashed : Bool      -- ghost: a crash happened
individual lost : Bool         -- ghost: a crash took a write that was acknowledged or seen
individual catchingUp : Bool   -- reopened, the khana not yet caught up with the log: reads wait
individual lastRead : Nat      -- what the last read saw
individual stale : Bool        -- ghost: a read missed a write that was acknowledged

#gen_state

after_init {
  logLen := 0
  durLen := 0
  khF := 0
  khDurF := 0
  acked := 0
  seen := 0
  isOpen := true
  crashed := false
  lost := false
  catchingUp := false
  lastRead := 0
  stale := false
}

-- A write is checked on the caught-up khana, then appended to the tail.
action append {
  require isOpen
  require khF = logLen
  require logLen < maxSeq
  logLen := logLen + 1
}

action fsync {
  require isOpen
  durLen := logLen
}

-- The khana absorbs a record as soon as it is in the tail, in parallel with the fsync.
action fold {
  require isOpen
  require khF < logLen
  khF := khF + 1
}

action ack {
  require isOpen
  require acked < durLen
  require acked < khF
  acked := acked + 1
}

action flushKhana {
  require isOpen
  khDurF := khF
}

-- A reader reads the khana in memory, once it has caught up after a reopen.
action read {
  require isOpen
  require ¬ catchingUp
  lastRead := khF
  if khF < acked then
    stale := true
  if seen < khF then
    seen := khF
}

-- The process dies: what is not fsynced is gone, the khana is what was on disk.  The next append uses the
-- lost seqs again, with other content.
action crash {
  require isOpen
  if durLen < seen ∨ durLen < acked then
    lost := true
  logLen := durLen
  khF := khDurF
  isOpen := false
  crashed := true
}

-- Reopen: a khana ahead of the log is rebuilt; either way it catches up by folding before reads are served.
action reopen {
  require ¬ isOpen
  if logLen < khF then
    khF := 0
    khDurF := 0
  isOpen := true
  catchingUp := true
}

-- The khana has folded the whole surviving log: reads are served again.
action caughtUp {
  require isOpen
  require catchingUp
  require khF = logLen
  catchingUp := false
}

#gen_spec

sat trace [seen_then_lost] {
  any 4 actions
  assert (lost)
}

sat trace [kh_ahead_after_crash] {
  any 4 actions
  assert (¬ isOpen ∧ logLen < khF)
}

end CrashParallel

veil module CrashAckEarly

immutable individual maxSeq : Nat

individual logLen : Nat        -- the tail holds 1 .. logLen (in the page cache)
individual durLen : Nat        -- 1 .. durLen are fsynced
individual khF : Nat           -- the khana in memory has absorbed 1 .. khF
individual khDurF : Nat        -- the khana on disk has absorbed 1 .. khDurF
individual acked : Nat         -- writes 1 .. acked were acknowledged
individual seen : Nat          -- a reader has seen 1 .. seen
individual isOpen : Bool
individual crashed : Bool      -- ghost: a crash happened
individual lost : Bool         -- ghost: a crash took a write that was acknowledged or seen
individual catchingUp : Bool   -- reopened, the khana not yet caught up with the log: reads wait
individual lastRead : Nat      -- what the last read saw
individual stale : Bool        -- ghost: a read missed a write that was acknowledged

#gen_state

after_init {
  logLen := 0
  durLen := 0
  khF := 0
  khDurF := 0
  acked := 0
  seen := 0
  isOpen := true
  crashed := false
  lost := false
  catchingUp := false
  lastRead := 0
  stale := false
}

-- A write is checked on the caught-up khana, then appended to the tail.
action append {
  require isOpen
  require khF = logLen
  require logLen < maxSeq
  logLen := logLen + 1
}

action fsync {
  require isOpen
  durLen := logLen
}

-- The khana absorbs a record as soon as it is in the tail, in parallel with the fsync.
action fold {
  require isOpen
  require khF < logLen
  khF := khF + 1
}

-- Acknowledged once absorbed, before the fsync.
action ack {
  require isOpen
  require acked < khF
  acked := acked + 1
}

action flushKhana {
  require isOpen
  khDurF := khF
}

-- A reader reads the khana in memory, once it has caught up after a reopen.
action read {
  require isOpen
  require ¬ catchingUp
  lastRead := khF
  if khF < acked then
    stale := true
  if seen < khF then
    seen := khF
}

-- The process dies: what is not fsynced is gone, the khana is what was on disk.  The next append uses the
-- lost seqs again, with other content.
action crash {
  require isOpen
  if durLen < seen ∨ durLen < acked then
    lost := true
  logLen := durLen
  khF := khDurF
  isOpen := false
  crashed := true
}

-- Reopen: a khana ahead of the log is rebuilt; either way it catches up by folding before reads are served.
action reopen {
  require ¬ isOpen
  if logLen < khF then
    khF := 0
    khDurF := 0
  isOpen := true
  catchingUp := true
}

-- The khana has folded the whole surviving log: reads are served again.
action caughtUp {
  require isOpen
  require catchingUp
  require khF = logLen
  catchingUp := false
}

#gen_spec

sat trace [acked_then_lost] {
  any 4 actions
  assert (lost ∧ seen = 0)
}

end CrashAckEarly
