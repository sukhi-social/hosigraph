/-
# hosigraph, as a model: the basic things

An event says that a fact began (`create`) or ended (`delete`).  The events are the truth; everything else
(the khana, the chunks' indexes) is derived from them and can be made again.

The model leaves out what does not change the architecture: values are numbers, entities are numbers, and an
event's seq is its place in the list of events (the n-th event has seq n+1), which is what the real store keeps
true (`folded-seq` counts events).
-/
import Mathlib.Logic.Relation
import Mathlib.Data.List.Infix

namespace Spec

abbrev Attr := Nat
abbrev Val := Nat

/-- An attribute holds one value at a time (a new one replaces it) or many. -/
inductive Card | one | many
  deriving DecidableEq, Repr

structure Schema where
  card : Attr → Card

/-- An operation, over the kind of reference `R` that names its entity.  The real code has two copies of this type
(the public API's, and `Hosigraph.Internal.Raw`'s with numbers); here it is one type, and `map` goes between them. -/
inductive OpOf (R : Type) where
  | create (e : R) (a : Attr) (v : Val)
  | delete (e : R) (a : Attr) (v : Val)
  deriving DecidableEq, Repr

def OpOf.map {R S : Type} (g : R → S) : OpOf R → OpOf S
  | .create e a v => .create (g e) a v
  | .delete e a v => .delete (g e) a v

/-- The store's own entity ids. -/
abbrev EId := Nat
/-- What the store keeps: operations on its own ids. -/
abbrev Op := OpOf EId

end Spec
