-- SPDX-License-Identifier: BlueOak-1.0.0
-- |
-- Module      : Hosigraph.Internal.Fold
-- Description : The khana as a pure fold of the events, oldest first: what spec/Hosigraph/Spec/Khana.lean says, in Haskell.
--
-- The khana answers "what holds now", and what holds now is the events folded oldest first, one 'forwardStep' each.
-- Datalevin and khana-rkt do this inside their transactions ("Hosigraph.Internal.Khana"); this is the same fold with
-- nothing around it, a set of facts in and a set of facts out.  It is what the khanas are checked against (a khana
-- is as good as any other if it holds what this gives), and what a newest-first reading ("Hosigraph.Internal.Backfill")
-- must end up with.
--
-- One step, as Spec.step has it:
--
-- * a __Create__ puts its value in; for an attribute of cardinality one it first takes out every other value of that
--   entity and attribute (the new value replaces the old one);
-- * a __Delete__ takes out exactly the fact it names, if it is there.  A Delete of a value that is not there does nothing.
--
-- An attribute the schema does not know is of cardinality one, as in the khana.
module Hosigraph.Internal.Fold
  ( Fact, manyIn, forwardStep, forwardFacts
  ) where

import qualified Data.Map.Strict as M
import qualified Data.Set as S

import           Hosigraph.Internal.Event
import           Takka.Types

-- | One fact of the khana: an entity, an attribute, a value.
type Fact = (HosiId, Keyword, Value)

-- | Whether the schema gives this attribute cardinality many.  One that it does not know is of cardinality one.
manyIn :: Schema -> Keyword -> Bool
manyIn schema a = maybe False ((== Many) . asCard) (M.lookup a schema)

-- | One event, applied to the facts that held before it.
forwardStep :: Schema -> S.Set Fact -> Event -> S.Set Fact
forwardStep schema s e = case evKind e of
  KCreate
    | manyIn schema a -> S.insert f s
    | otherwise       -> S.insert f (S.filter (\(i', a', _) -> (i', a') /= (i, a)) s)
  KDelete             -> S.delete f s
  where f@(i, a, _) = (evId e, evAttr e, evVal e)

-- | The facts that a list of events (oldest first) makes, from none.
forwardFacts :: Schema -> [Event] -> S.Set Fact
forwardFacts schema = foldl' (forwardStep schema) S.empty
