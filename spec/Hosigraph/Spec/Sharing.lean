/-
# Sharing a khana file with readers in other processes

redb opens a file in one of three ways.  An exclusive writer shares it with nobody; a shared writer (one per
file, durable commits only) shares it with readers; readers share it with readers and the shared writer.

Whether a khana is shared is a mark in the world (`khana-rkt/sharing`), not each writer's configuration: a reader
opens the file only when the mark says so, and the writer takes its mode from the mark.  Then no writer is ever
refused because a reader is there.
-/
import Hosigraph.Spec.Basic

namespace Spec

inductive Mode | exclusive | sharedWriter | reader
  deriving DecidableEq, Repr

/-- May the two be open on one file at once? -/
def coexist : Mode → Mode → Bool
  | .reader, .reader => true
  | .sharedWriter, .reader => true
  | .reader, .sharedWriter => true
  | _, _ => false

theorem coexist_comm (a b : Mode) : coexist a b = coexist b a := by
  cases a <;> cases b <;> rfl

/-- The writer's mode, from the world's mark. -/
def writerMode (shared : Bool) : Mode := if shared then .sharedWriter else .exclusive

/-- A reader opens the file only when the mark says it is shared. -/
def readerMayOpen (shared : Bool) : Bool := shared

theorem mark_writer_never_refused (shared : Bool) (h : readerMayOpen shared = true) :
    coexist (writerMode shared) .reader = true := by
  cases shared <;> simp_all [readerMayOpen, writerMode, coexist]

/-- With the mode taken from the writer's own configuration instead, a reader can lock the writer out. -/
theorem config_writer_refused : ∃ cfg : Bool, coexist (writerMode cfg) .reader = false :=
  ⟨false, rfl⟩

/-- What sharing costs: a shared writer must make each commit durable (an fsync, about 0.3 ms on this
machine, against 9 µs). -/
def mustSync : Mode → Bool
  | .sharedWriter => true
  | _ => false

end Spec
