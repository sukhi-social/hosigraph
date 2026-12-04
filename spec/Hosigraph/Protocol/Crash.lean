module

public import Veil

/-!
# V4: crash and reopen (Veil)

A write goes: checked on the caught-up khana, appended to the tail, fsynced, absorbed by the khana, acknowledged.
The khana is flushed to disk now and then.  A crash keeps the fsynced part of the tail and the khana as last
flushed; reopen rebuilds a khana that is ahead of the log and otherwise catches up by folding.  Readers read the
khana in memory.  `lost` (ghost): a crash took a write that a client was told about or a reader saw, so its seq
is used again for another write.

The design checked here (`Crash`): absorb only what is fsynced, acknowledge only what is fsynced.  `never_lost`;
and the khana is never ahead of the log (`kh_le_log`), so reopen never needs to rebuild (model check; invariants
proved).  This is the durability half of Impl.Refine's bisimulation: a crash is one more internal step.

* `CrashParallel`: the khana absorbs a record before its fsync (absorb in parallel with the fsync, for latency):
  a reader sees a write, the process dies, the write is gone (`seen_then_lost`).  This is the read that Lib.
  Consistency's `weak_not_sequential` rules out of sequential consistency.  Reopen is still safe, by the rebuild
  (`kh_ahead_after_crash`: after a flush, the khana on disk can be ahead of the log).
* `CrashAckEarly`: acknowledged before the fsync: an acknowledged write is lost (`acked_then_lost`).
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

-- A reader reads the khana in memory.
action read {
  require isOpen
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

-- Reopen: a khana ahead of the log is rebuilt; otherwise it catches up by folding.
action reopen {
  require ¬ isOpen
  if logLen < khF then
    khF := 0
    khDurF := 0
  isOpen := true
}

invariant [dur_le_log] durLen ≤ logLen
invariant [kh_le_dur] khF ≤ durLen
invariant [khdur_le_kh] khDurF ≤ khF
invariant [acked_le_dur] acked ≤ durLen
invariant [seen_le_dur] seen ≤ durLen
safety [kh_le_log] khF ≤ logLen
safety [never_lost] ¬ lost

set_option veil.smt.trust false
#gen_spec

#model_check { } { maxSeq := 3 }

sat trace [acked_survives_crash] {
  any 7 actions
  assert (crashed ∧ isOpen ∧ acked ≥ 1 ∧ khF ≥ 1)
}

#check_invariants

end Crash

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

-- A reader reads the khana in memory.
action read {
  require isOpen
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

-- Reopen: a khana ahead of the log is rebuilt; otherwise it catches up by folding.
action reopen {
  require ¬ isOpen
  if logLen < khF then
    khF := 0
    khDurF := 0
  isOpen := true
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

-- A reader reads the khana in memory.
action read {
  require isOpen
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

-- Reopen: a khana ahead of the log is rebuilt; otherwise it catches up by folding.
action reopen {
  require ¬ isOpen
  if logLen < khF then
    khF := 0
    khDurF := 0
  isOpen := true
}

#gen_spec

sat trace [acked_then_lost] {
  any 4 actions
  assert (lost ∧ seen = 0)
}

end CrashAckEarly
