/-
# Refusal: the khana checks, and the log is cut back

The model so far has `step` total.  The real khana is also the checker: a unique identity that is already taken,
or a value the schema does not allow, is refused by the khana's transaction.  The event is in the log by then (the
log is written first), so a refused batch that nobody was told was written is cut back out of the log
(`Raw.hs`: "a batch kept after a lost reply … is cut").

So the events are the truth only of what the khana accepted: the cache decides what the truth may hold.  A cut
takes events away without moving the generation; it is still safe for readers, because it only takes events the
khana never folded (after `folded`), and a reader reads up to its cut F = `folded` and no further.
-/
import Hosigraph.Spec.Reader

namespace Spec

namespace World

/-- Keep the first `n` events (only the tail is cut; sealed chunks hold events the khana folded). -/
def cutTo (w : World) (n : Nat) : World :=
  { w with tail := w.tail.take (n - w.chunks.flatten.length) }

theorem events_cutTo (w : World) {n : Nat} (hn : w.chunks.flatten.length ≤ n) :
    (w.cutTo n).events = w.events.take n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [cutTo, events, Nat.add_sub_cancel_left, List.take_length_add_append]

@[simp] theorem gen_cutTo (w : World) (n : Nat) : (w.cutTo n).gen = w.gen := rfl

end World

/-- A cut is not a growth, and the generation does not say so. -/
theorem cut_does_not_grow : ∃ (w : World) (n : Nat), (w.cutTo n).gen = w.gen ∧ ¬ Grows w (w.cutTo n) := by
  refine ⟨⟨[], [.create 0 0 0], 0⟩, 0, rfl, ?_⟩
  simp [Grows, World.cutTo, World.events]

/-- A reader that read the khana at F = `folded` still reads the same events up to F after a cut of what the
khana did not fold. -/
theorem cut_keeps_readers {h : Hosi} (hi : h.Inv) {n : Nat}
    (hc : h.world.chunks.flatten.length ≤ n) (hf : h.folded ≤ n) :
    fold h.schema ((h.world.cutTo n).events.take h.folded) = h.khana := by
  rw [World.events_cutTo _ hc, List.take_take, Nat.min_eq_left hf, hi.2]

end Spec
