/-
# P1: the history only grows

The history is a list of events, and a write appends to it.  Nothing else ever changes it: erasing is an event
too (Impl.Erase), and a refused write never reaches it (Impl.Rule).

Growing is then being a prefix, and in a list a prefix is a left factor: `w <+: w'` is `∃ z, w ++ z = w'`.  A
reader's cut is a length; read later, the history up to it is what it was (`take_stable`).
-/
import Mathlib.Data.List.Infix

namespace Core

variable {E : Type}

/-- A history grows into another. -/
abbrev Grows (w w' : List E) : Prop := w <+: w'

theorem Grows.factor {w w' : List E} (h : Grows w w') : ∃ z, w' = w ++ z := by
  obtain ⟨z, rfl⟩ := h; exact ⟨z, rfl⟩

theorem grows_append (w z : List E) : Grows w (w ++ z) := ⟨z, rfl⟩

theorem Grows.trans {a b c : List E} (h1 : Grows a b) (h2 : Grows b c) : Grows a c := List.IsPrefix.trans h1 h2

/-- A cut at `n`, read after any growth, reads what it read. -/
theorem take_stable {w w' : List E} (h : Grows w w') {n : Nat} (hn : n ≤ w.length) : w'.take n = w.take n := by
  obtain ⟨z, rfl⟩ := h
  exact List.take_append_of_le_length hn

end Core
