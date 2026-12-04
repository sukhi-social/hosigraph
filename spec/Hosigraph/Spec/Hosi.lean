/-
# A hosi: a world and its khana

The khana keeps, in the same transaction as its data, the seq of the last event it has folded (`folded`).
That one number is the whole contract between the truth and the cache:

    khana = fold (the first `folded` events)

Every operation keeps it.  A write whose khana part fails, or whose outcome is not known, leaves the khana
behind; nothing else needs to be done then, because `catchUp` folds what is missing.
-/
import Hosigraph.Spec.Events

namespace Spec

structure Hosi where
  schema : Schema
  world : World
  khana : Facts
  folded : Nat

namespace Hosi

def Inv (h : Hosi) : Prop :=
  h.folded ≤ h.world.events.length ∧ h.khana = fold h.schema (h.world.events.take h.folded)

def CaughtUp (h : Hosi) : Prop := h.folded = h.world.events.length

/-- A write: the event first (the truth), then the khana, with its `folded` in the same transaction. -/
def write (h : Hosi) (o : Op) : Hosi :=
  { h with world := h.world.append o, khana := step h.schema h.khana o, folded := h.folded + 1 }

/-- The event is written; the khana's transaction failed, or it is not known whether it committed (then
the khana is read again from its store: either way it holds a fold of a prefix, see `Inv`). -/
def writeUncertain (h : Hosi) (o : Op) : Hosi := { h with world := h.world.append o }

/-- Fold the events the khana has not seen. -/
def catchUp (h : Hosi) : Hosi :=
  { h with khana := (h.world.events.drop h.folded).foldl (step h.schema) h.khana,
           folded := h.world.events.length }

/-- Throw the khana away and fold every event again. -/
def rebuild (h : Hosi) : Hosi :=
  { h with khana := fold h.schema h.world.events, folded := h.world.events.length }

def sealTail (h : Hosi) : Hosi := { h with world := h.world.sealTail }

theorem write_inv {h : Hosi} (hi : h.Inv) (hc : h.CaughtUp) (o : Op) : (h.write o).Inv := by
  obtain ⟨-, hk⟩ := hi
  unfold CaughtUp at hc
  refine ⟨by simp [write, hc], ?_⟩
  simp only [write, World.events_append, hk, hc]
  rw [show h.world.events.length + 1 = (h.world.events ++ [o]).length by simp, List.take_length,
    List.take_length, fold_snoc]

/-- A write must come after a catch-up: written on a khana that is behind, the khana skips the events it had
not folded, and `folded` claims them. -/
theorem write_needs_caughtUp :
    ∃ (h : Hosi) (o : Op), h.Inv ∧ ¬ h.CaughtUp ∧ ¬ (h.write o).Inv := by
  refine ⟨⟨⟨fun _ => .one⟩, ⟨[], [.create 0 0 1], 0⟩, Facts.empty, 0⟩, .create 0 1 1,
    ⟨by simp, by simp [fold]⟩, by simp [CaughtUp, World.events], ?_⟩
  rintro ⟨-, hk⟩
  have := congrFun (congrFun (congrFun hk 0) 0) 1
  simp [write, World.events, World.append, fold, step, Facts.empty, List.foldl] at this

theorem writeUncertain_inv {h : Hosi} (hi : h.Inv) (o : Op) : (h.writeUncertain o).Inv := by
  obtain ⟨hle, hk⟩ := hi
  refine ⟨by simp [writeUncertain]; omega, ?_⟩
  simp [writeUncertain, hk, List.take_append_of_le_length hle]

theorem catchUp_inv {h : Hosi} (hi : h.Inv) : h.catchUp.Inv := by
  obtain ⟨-, hk⟩ := hi
  refine ⟨le_refl _, ?_⟩
  simp [catchUp, hk, ← fold_append]

/-- After a catch-up the khana is the truth, folded. -/
theorem catchUp_truth {h : Hosi} (hi : h.Inv) : h.catchUp.khana = fold h.schema h.world.events := by
  obtain ⟨-, hk⟩ := hi
  simp [catchUp, hk, ← fold_append]

theorem rebuild_inv (h : Hosi) : h.rebuild.Inv := by
  simp [Inv, rebuild]

theorem sealTail_inv {h : Hosi} (hi : h.Inv) : h.sealTail.Inv := by
  simpa [Inv, sealTail] using hi

/-- A catch-up and a rebuild give the same khana: the khana is a cache, and either way of filling it will do. -/
theorem catchUp_eq_rebuild {h : Hosi} (hi : h.Inv) : h.catchUp = h.rebuild := by
  have := catchUp_truth hi
  cases h; simp_all [catchUp, rebuild]

end Hosi
end Spec
