module

public import Veil

/-!
# V2, continued: a dead reader's pin, and `clean` (Veil)

khana-rkt-main: a long read holds its pin file with a shared `flock`; a writer that can take the lock
exclusively knows the reader is dead and removes the file.  `clean` promises that what was erased is gone from
the disk; a pin holds that up, so `clean` reports what is still held.

`PinClean`: the reader still never reads deleted files (`never_broken`), and `clean` says "gone" only when the
erased data's files are deleted (`clean_true`) (model check; invariants proved).  A reader that dies holding a pin
need not hold `clean` up for ever: its pin can be removed, and `clean` then succeeds (`dead_reader_released`, a
trace: that this can happen, not that it will).  That it will needs fairness, which is not checked here: the
model lets `clean` run again and again while no writer reaps the dead reader's pin.  A `clean` that tries the pin
files' locks itself, before it sweeps, would give it.

* `PinNoFlock`: removing a pin file without taking its lock removes a live reader's pin, and its files are
  deleted under it (`live_pin_removed`).
-/

veil module PinClean

immutable individual maxGen : Nat

individual gen : Nat
individual gone : Nat          -- the files of generations 1 .. gone are deleted
individual erasedIn : Nat      -- an erase's data is in the files of generations 1 .. erasedIn (0: none)
individual pin : Nat
individual pc : Nat
individual rg : Nat
individual alive : Bool        -- the reader process (its shared flock held)
individual cleanOk : Bool      -- `clean` answered "erased data gone"
individual broken : Bool       -- ghost: the reader read a chunk whose files were deleted

#gen_state

after_init {
  gen := 1
  gone := 0
  erasedIn := 0
  pin := 0
  pc := 0
  rg := 0
  alive := true
  cleanOk := false
  broken := false
}

action bump {
  require gen < maxGen
  gen := gen + 1
}

-- An erase rewrites the files: the erased data stays in the older generations' files until they are deleted.
action erase {
  require gen < maxGen
  erasedIn := gen
  gen := gen + 1
  cleanOk := false
}

action readManifest {
  require alive
  require pc = 0
  rg := gen
  pc := 1
}

action writePin {
  require alive
  require pc = 1
  pin := rg
  pc := 2
}

action recheck {
  require alive
  require pc = 2
  if gen = rg then
    pc := 3
  else
    rg := gen
    pin := gen
}

action readChunk {
  require alive
  require pc = 3
  if rg ≤ gone then
    broken := true
}

action finishRead {
  require alive
  require pc = 3
  pin := 0
  pc := 0
}

-- The reader process dies: its pin file stays, its flock goes.
action die {
  require alive
  alive := false
}

action sweep {
  if pin = 0 then
    gone := gen - 1
  else
    if gone < pin - 1 then
      gone := pin - 1
}

-- `clean`: sweep, then say whether the erased data is gone; if not, a reader's pin holds it (reported).
action clean {
  if pin = 0 then
    gone := gen - 1
  else
    if gone < pin - 1 then
      gone := pin - 1
  if erasedIn ≤ gone then
    cleanOk := true
  else
    cleanOk := false
}

-- The writer takes the pin file's lock exclusively: it can only when the reader is dead; then it removes the pin.
action reap {
  require ¬ alive
  pin := 0
}

invariant [gen_pos] 1 ≤ gen
invariant [gone_lt_gen] gone < gen
invariant [erased_lt_gen] erasedIn < gen
invariant [pin_le_gen] pin ≤ gen
invariant [pc_le] pc ≤ 3
invariant [idle_unpinned] pc = 0 → pin = 0
invariant [read_unpinned] pc = 1 → pin = 0 ∧ 1 ≤ rg ∧ rg ≤ gen
invariant [pinned] alive ∧ pc = 2 → pin = rg ∧ 1 ≤ rg ∧ rg ≤ gen
invariant [reading] alive ∧ pc = 3 → pin = rg ∧ gone < rg ∧ rg ≤ gen
invariant [clean_true] cleanOk → erasedIn ≤ gone
safety [never_broken] ¬ broken

set_option veil.smt.trust false
#gen_spec

#model_check { } { maxGen := 4 }

sat trace [clean_held_by_reader] {
  any 6 actions
  assert (alive ∧ pc = 3 ∧ 1 ≤ erasedIn ∧ ¬ cleanOk)
}

sat trace [dead_reader_released] {
  any 8 actions
  assert (¬ alive ∧ 1 ≤ erasedIn ∧ cleanOk)
}

#check_invariants

end PinClean

veil module PinNoFlock

immutable individual maxGen : Nat

individual gen : Nat
individual gone : Nat          -- the files of generations 1 .. gone are deleted
individual erasedIn : Nat      -- an erase's data is in the files of generations 1 .. erasedIn (0: none)
individual pin : Nat
individual pc : Nat
individual rg : Nat
individual alive : Bool        -- the reader process (its shared flock held)
individual cleanOk : Bool      -- `clean` answered "erased data gone"
individual broken : Bool       -- ghost: the reader read a chunk whose files were deleted

#gen_state

after_init {
  gen := 1
  gone := 0
  erasedIn := 0
  pin := 0
  pc := 0
  rg := 0
  alive := true
  cleanOk := false
  broken := false
}

action bump {
  require gen < maxGen
  gen := gen + 1
}

-- An erase rewrites the files: the erased data stays in the older generations' files until they are deleted.
action erase {
  require gen < maxGen
  erasedIn := gen
  gen := gen + 1
  cleanOk := false
}

action readManifest {
  require alive
  require pc = 0
  rg := gen
  pc := 1
}

action writePin {
  require alive
  require pc = 1
  pin := rg
  pc := 2
}

action recheck {
  require alive
  require pc = 2
  if gen = rg then
    pc := 3
  else
    rg := gen
    pin := gen
}

action readChunk {
  require alive
  require pc = 3
  if rg ≤ gone then
    broken := true
}

action finishRead {
  require alive
  require pc = 3
  pin := 0
  pc := 0
}

-- The reader process dies: its pin file stays, its flock goes.
action die {
  require alive
  alive := false
}

action sweep {
  if pin = 0 then
    gone := gen - 1
  else
    if gone < pin - 1 then
      gone := pin - 1
}

-- `clean`: sweep, then say whether the erased data is gone; if not, a reader's pin holds it (reported).
action clean {
  if pin = 0 then
    gone := gen - 1
  else
    if gone < pin - 1 then
      gone := pin - 1
  if erasedIn ≤ gone then
    cleanOk := true
  else
    cleanOk := false
}

-- The pin file is removed without the lock: a live reader's pin too.
action reap {
  pin := 0
}

#gen_spec

sat trace [live_pin_removed] {
  any 7 actions
  assert (broken)
}

end PinNoFlock
