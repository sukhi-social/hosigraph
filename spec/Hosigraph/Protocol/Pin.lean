module

public import Veil

/-!
# V2: pins (Veil)

khana-rkt-main, "Chunks that go away".  A long reader writes the generation G it read into its pin file, reads
the manifest again and checks it is still G (if not, it pins the new one and checks again), reads, and unpins.
The writer, when it retires files of generation G or older, deletes them only if no live pin is ≤ G; the rest wait
in `events/retired` for a later sweep.

`Pin`: the reader never reads a chunk whose files were deleted (`never_broken`; model check, invariants proved).
That the read then finishes, under any writer, is Lib/Divergence's `pinned_finishes`; without the pin it may
not (`unpinned_may_starve`).  Its bound of K + 1 reader steps counts from a pin that has been checked: taking the
pin (write G, look again, perhaps write the new one) can go round again each time the writer moves the generation
in between, and nothing here bounds how often that happens under a busy writer.  Each part of the pin is needed:

* `PinNoRecheck`: without the second look at the manifest, the writer can move the generation and delete the
  reader's files between its first look and its pin (`gone_before_pinned`).
* `PinIgnored`: a sweep that does not look at the pins deletes the files under a pinned reader
  (`gone_under_pin`).

Not modelled here: the `flock` on the pin file (a dead reader's pin is removed), and `clean`'s wait for readers;
Protocol/PinClean has both.
-/

veil module Pin

immutable individual maxGen : Nat

individual gen : Nat           -- the manifest's generation
individual gone : Nat          -- the files of generations 1 .. gone are deleted
individual pin : Nat           -- the reader's pin file: 0, or a generation
individual pc : Nat            -- 0 idle, 1 manifest read, 2 pin written, 3 reading
individual rg : Nat            -- the generation the reader reads
individual broken : Bool       -- ghost: the reader read a chunk whose files were deleted

#gen_state

after_init {
  gen := 1
  gone := 0
  pin := 0
  pc := 0
  rg := 0
  broken := false
}

-- A rewrite or an erase: the files of the older generation are retired.
action bump {
  require gen < maxGen
  gen := gen + 1
}

action readManifest {
  require pc = 0
  rg := gen
  pc := 1
}

action readChunk {
  require pc = 3
  if rg ≤ gone then
    broken := true
}

action finishRead {
  require pc = 3
  pin := 0
  pc := 0
}

-- The writer deletes retired files of generation G only if no live pin is ≤ G.
action sweep {
  if pin = 0 then
    gone := gen - 1
  else
    if gone < pin - 1 then
      gone := pin - 1
}

action writePin {
  require pc = 1
  pin := rg
  pc := 2
}

-- Read the manifest again: if the generation moved, pin the new one and check again.
action recheck {
  require pc = 2
  if gen = rg then
    pc := 3
  else
    rg := gen
    pin := gen
}

invariant [gen_pos] 1 ≤ gen
invariant [gone_lt_gen] gone < gen
invariant [pin_le_gen] pin ≤ gen
invariant [pc_le] pc ≤ 3
invariant [idle_unpinned] pc = 0 → pin = 0
invariant [read_unpinned] pc = 1 → pin = 0 ∧ 1 ≤ rg ∧ rg ≤ gen
invariant [pinned] pc = 2 → pin = rg ∧ 1 ≤ rg ∧ rg ≤ gen
invariant [reading] pc = 3 → pin = rg ∧ gone < rg ∧ rg ≤ gen
safety [never_broken] ¬ broken

set_option veil.smt.trust false
#gen_spec

#model_check { } { maxGen := 4 }

sat trace [read_through_a_bump] {
  any 6 actions
  readChunk
  assert (pc = 3 ∧ rg < gen ∧ gone + 1 = rg ∧ ¬ broken)
}

#check_invariants

end Pin

veil module PinNoRecheck

immutable individual maxGen : Nat

individual gen : Nat           -- the manifest's generation
individual gone : Nat          -- the files of generations 1 .. gone are deleted
individual pin : Nat           -- the reader's pin file: 0, or a generation
individual pc : Nat            -- 0 idle, 1 manifest read, 2 pin written, 3 reading
individual rg : Nat            -- the generation the reader reads
individual broken : Bool       -- ghost: the reader read a chunk whose files were deleted

#gen_state

after_init {
  gen := 1
  gone := 0
  pin := 0
  pc := 0
  rg := 0
  broken := false
}

-- A rewrite or an erase: the files of the older generation are retired.
action bump {
  require gen < maxGen
  gen := gen + 1
}

action readManifest {
  require pc = 0
  rg := gen
  pc := 1
}

action readChunk {
  require pc = 3
  if rg ≤ gone then
    broken := true
}

action finishRead {
  require pc = 3
  pin := 0
  pc := 0
}

-- The writer deletes retired files of generation G only if no live pin is ≤ G.
action sweep {
  if pin = 0 then
    gone := gen - 1
  else
    if gone < pin - 1 then
      gone := pin - 1
}

-- The pin is written, and the read starts, with no second look at the manifest.
action writePin {
  require pc = 1
  pin := rg
  pc := 3
}

#gen_spec

sat trace [gone_before_pinned] {
  any 5 actions
  assert (broken)
}

end PinNoRecheck

veil module PinIgnored

immutable individual maxGen : Nat

individual gen : Nat           -- the manifest's generation
individual gone : Nat          -- the files of generations 1 .. gone are deleted
individual pin : Nat           -- the reader's pin file: 0, or a generation
individual pc : Nat            -- 0 idle, 1 manifest read, 2 pin written, 3 reading
individual rg : Nat            -- the generation the reader reads
individual broken : Bool       -- ghost: the reader read a chunk whose files were deleted

#gen_state

after_init {
  gen := 1
  gone := 0
  pin := 0
  pc := 0
  rg := 0
  broken := false
}

-- A rewrite or an erase: the files of the older generation are retired.
action bump {
  require gen < maxGen
  gen := gen + 1
}

action readManifest {
  require pc = 0
  rg := gen
  pc := 1
}

action readChunk {
  require pc = 3
  if rg ≤ gone then
    broken := true
}

action finishRead {
  require pc = 3
  pin := 0
  pc := 0
}

-- The writer deletes every retired file, pin or no pin.
action sweep {
  gone := gen - 1
}

action writePin {
  require pc = 1
  pin := rg
  pc := 2
}

-- Read the manifest again: if the generation moved, pin the new one and check again.
action recheck {
  require pc = 2
  if gen = rg then
    pc := 3
  else
    rg := gen
    pin := gen
}

#gen_spec

sat trace [gone_under_pin] {
  any 6 actions
  assert (broken)
}

end PinIgnored
