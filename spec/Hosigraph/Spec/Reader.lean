/-
# Readers: one cut, read at different moments

A reader (in another process, or a thread beside the writer) reads the khana at some moment, and the events at
some later moment.  It takes the khana's `folded` = F as its cut, and reads only the events with seq ≤ F.
That is consistent exactly when the events up to F have not changed in between: when the world has only grown.

Appends and seals only grow it.  An erase does not; it moves the manifest's generation on, so a reader that sees
the same generation before and after has seen a world that only grew.  That is why readers check (or pin) the
generation, and why nothing else needs a lock.
-/
import Hosigraph.Spec.Hosi

namespace Spec

/-- The events of `w` are a prefix of those of `w'`. -/
def Grows (w w' : World) : Prop := w.events <+: w'.events

/-- What a writer may do to a world. -/
inductive Step : World → World → Prop
  | append (w : World) (o : Op) : Step w (w.append o)
  | sealTail (w : World) : Step w w.sealTail
  | erase (w : World) (keep : Op → Bool) : Step w (w.erase keep)

theorem Step.gen_le {w w' : World} : Step w w' → w.gen ≤ w'.gen := by
  rintro (_ | _ | _) <;> simp

theorem Steps.gen_le {w w' : World} (h : Relation.ReflTransGen Step w w') : w.gen ≤ w'.gen := by
  induction h with
  | refl => exact le_refl _
  | tail _ hs ih => exact le_trans ih hs.gen_le

theorem Step.grows_of_gen {w w' : World} : Step w w' → w'.gen = w.gen → Grows w w' := by
  rintro (_ | _ | _) hg
  · simp [Grows]
  · simp [Grows]
  · simp at hg

/-- The same generation at both ends: the world only grew, through any number of writes. -/
theorem Steps.grows_of_gen {w w' : World} (h : Relation.ReflTransGen Step w w') (hg : w'.gen = w.gen) :
    Grows w w' := by
  induction h with
  | refl => exact List.prefix_refl _
  | @tail m m' hm hs ih =>
    have h1 := Steps.gen_le hm
    have h2 := hs.gen_le
    exact (ih (by omega)).trans (hs.grows_of_gen (by omega))

/-- An erase can take back what a reader has already read. -/
theorem erase_does_not_grow : ∃ (w : World) (keep : Op → Bool), ¬ Grows w (w.erase keep) := by
  refine ⟨⟨[], [.create 0 0 0], 0⟩, fun _ => false, ?_⟩
  simp [Grows, World.events, World.erase]

/-- The events a reader reads up to its cut F, from a world that has grown since F was taken, are those the
khana folded. -/
theorem take_of_grows {w w' : World} {n : Nat} (hg : Grows w w') (hn : n ≤ w.events.length) :
    w'.events.take n = w.events.take n := by
  obtain ⟨t, ht⟩ := hg
  rw [← ht, List.take_append_of_le_length hn]

/-- One cut: the khana a reader took from `h`, and events it reads later from any world the writer has made
since with the generation unchanged, agree. -/
theorem cut_consistent {h : Hosi} (hi : h.Inv) {w' : World}
    (hw : Relation.ReflTransGen Step h.world w') (hg : w'.gen = h.world.gen) :
    fold h.schema (w'.events.take h.folded) = h.khana := by
  rw [take_of_grows (Steps.grows_of_gen hw hg) hi.1, hi.2]

end Spec
