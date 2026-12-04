/-
# The world: sealed chunks and the tail

New events go to the tail (a log).  `sealTail` turns the tail into a chunk (with its indexes, a filter, and a line
in the manifest, swapped in by one rename).  What a reader of events sees is the chunks' events, then the
tail's: sealing changes where events are kept, never which events there are.

`erase` is the one operation that takes events away (the right to be forgotten): every chunk that holds one is
written again without it, and the manifest's generation moves on.
-/
import Hosigraph.Spec.Khana

namespace Spec

structure World where
  chunks : List (List Op)
  tail : List Op
  /-- the manifest's generation: moved on by an erase -/
  gen : Nat

namespace World

def events (w : World) : List Op := w.chunks.flatten ++ w.tail

def append (w : World) (o : Op) : World := { w with tail := w.tail ++ [o] }

def sealTail (w : World) : World := { w with chunks := w.chunks ++ [w.tail], tail := [] }

def erase (w : World) (keep : Op → Bool) : World :=
  { chunks := w.chunks.map (·.filter keep), tail := w.tail.filter keep, gen := w.gen + 1 }

@[simp] theorem events_append (w : World) (o : Op) : (w.append o).events = w.events ++ [o] := by
  simp [events, append]

/-- Sealing keeps the events as they are. -/
@[simp] theorem events_sealTail (w : World) : w.sealTail.events = w.events := by
  simp [events, sealTail]

theorem events_erase (w : World) (keep : Op → Bool) : (w.erase keep).events = w.events.filter keep := by
  simp [events, erase, List.filter_append, List.filter_flatten]

@[simp] theorem gen_append (w : World) (o : Op) : (w.append o).gen = w.gen := rfl
@[simp] theorem gen_sealTail (w : World) : w.sealTail.gen = w.gen := rfl
@[simp] theorem gen_erase (w : World) (keep : Op → Bool) : (w.erase keep).gen = w.gen + 1 := rfl

end World
end Spec
