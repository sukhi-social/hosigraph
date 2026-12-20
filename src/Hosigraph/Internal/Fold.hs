-- SPDX-License-Identifier: BlueOak-1.0.0
{-# LANGUAGE CPP #-}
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
--
-- /All that is kept./  The khana is one of three things hosigraph keeps; spec/Hosigraph/Impl/Hosi.lean has them as one
-- summary, @hosiS = khanaS × registryS × erasedS@.  'Kept' is that summary here, as plain values, and 'keptStep' folds one
-- record into it:
--
-- * the __facts__, as above;
-- * the __registry__ of public ids (Impl/Registry.lean, Design 3): a public id goes to the entity it was given to first
--   (the smallest seq), and is never forgotten, a delete and an erase leave it;
-- * the __erased__ ids (Impl/Erase.lean): a set that only grows.
--
-- The registry and the erased ids come out the same in whatever order the records are folded (the Lean @Comm@); the
-- facts are folded oldest first.  An erase takes nothing out of the facts: 'nowFacts' and 'resolveNow' ask the erased ids
-- first, as Erase.lean's @query@ does, and that is the fold of the events with the erased entities' left out ('visible').
--
-- In the real thing these live in three places (the khana's transaction, the primary-key index of the khana with a cache,
-- the erase records under the manifest).  An erase takes the entity's primary id out of the khana, but not out of the
-- world: its digest stays in the file of retired public ids (@erase/retired-N.txt@), and a write that gives it to a new
-- entity is refused, as Design 3's registry refuses it.  What the registry keeps beyond that (the erased entity it
-- names) the real one does not keep: the value goes, only the fact that it was taken stays.
module Hosigraph.Internal.Fold
  ( Fact, manyIn, forwardStep, forwardFacts
  , Rec(..), Kept(..), emptyKept, keptStep, keptOf
  , visible, nowFacts, resolveNow, idOnce
  , carryEvents
  ) where

import           Data.List (sortOn)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)

import           Hosigraph.Internal.Event
import qualified Hosigraph.Internal.Erase as Erase
import           Takka.Types
#ifdef SARA_RULES
import qualified SaraCarry as Sara
#endif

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

-- ---------------------------------------------------------------------------
-- All that is kept

-- | One record of the log: an event, or an erase of some ids.
data Rec = REvent !Event | RErase !Erase.EraseSet
  deriving (Eq, Show)

-- | What hosigraph keeps, as one value.
data Kept = Kept
  { kFacts    :: !(S.Set Fact)                       -- ^ the khana: every event folded in, erased entities' too
  , kRegistry :: !(M.Map Value (Word64, HosiId))      -- ^ a public id, the seq that first gave it, and the entity it went to
  , kErased   :: !Erase.EraseSet                     -- ^ the ids that are gone
  } deriving (Eq, Show)

emptyKept :: Kept
emptyKept = Kept S.empty M.empty Erase.empty

-- | One record folded in.  The primary-key attribute, if there is one, is what feeds the registry.  Of two bindings of one
-- public id, the one with the smaller seq stays (then the smaller entity, as Registry.lean's @pick@ has it), so the
-- registry does not depend on the order the records come in.
keptStep :: Schema -> Maybe Keyword -> Kept -> Rec -> Kept
keptStep schema pk k r = case r of
  RErase set -> k { kErased = Erase.union set (kErased k) }
  REvent e   -> k { kFacts = forwardStep schema (kFacts k) e
                  , kRegistry = case pk of
                      Just a | evKind e == KCreate, evAttr e == a -> M.insertWith min (evVal e) (evSeq e, evId e) (kRegistry k)
                      _ -> kRegistry k }

-- | The records (oldest first), folded from nothing.
keptOf :: Schema -> Maybe Keyword -> [Rec] -> Kept
keptOf schema pk = foldl' (keptStep schema pk) emptyKept

-- | The events of the ids that are not erased (Erase.lean's @visible@).
visible :: Erase.EraseSet -> [Event] -> [Event]
visible erased = filter (not . (`Erase.member` erased) . evId)

-- | What holds now: the erased ids first, then the facts.
nowFacts :: Kept -> S.Set Fact
nowFacts k = S.filter (\(i, _, _) -> not (Erase.member i (kErased k))) (kFacts k)

-- | The entity a public id names now: the registry, then the erased ids.  An erased entity is named by no one.
resolveNow :: Kept -> Value -> Maybe HosiId
resolveNow k p = case M.lookup p (kRegistry k) of
  Just (_, i) | not (Erase.member i (kErased k)) -> Just i
  _ -> Nothing

-- | Design 3's rule, read off the registry: a public id goes to one entity, ever.  Every other event passes.
idOnce :: Maybe Keyword -> Kept -> Event -> Bool
idOnce pk k e = case pk of
  Just a | evKind e == KCreate, evAttr e == a -> maybe True ((== evId e) . snd) (M.lookup (evVal e) (kRegistry k))
  _ -> True

-- ---------------------------------------------------------------------------
-- The carry

-- | The carry (繰越), as a bookkeeper closes a period: of the events up to @cut@, keep only what makes "now" at the cut,
-- and keep every event after it as it is.
--
-- What makes now at the cut is, for each fact that holds then, the /last/ Create of it up to the cut.  Every other event
-- up to the cut goes: a Create and the Delete that took it out again, a Create that a newer Create of a cardinality-one
-- attribute replaced (there is no Delete for that, the newer Create wins), a Delete of a value that was not there.  The
-- events that are kept keep their seq; nothing new is made.
--
-- Why "now" does not change: the fold goes one (entity, attribute) at a time, and for each the kept events up to the cut
-- put in exactly the facts that held at the cut (one Create each, and for a cardinality-one attribute only one fact can
-- hold), so the facts at the cut are the same; every later event is the same, and folds from the same facts.  Not only
-- "now" today but "now" after any events that come later is the same.  The tests check this (QuickCheck).
--
-- @keep a@ says an attribute whose events all stay, whatever the cut: for one the host needs the whole story of (a
-- public id, which goes to the entity it was given to first).  Since the fold goes one (entity, attribute) at a time,
-- keeping one attribute's events whole does not change what the rule does to the others.
--
-- The events come in any order; they come out oldest first.
--
-- With the cabal flag @sara-rules@ the choice is made by sara/hosi/impl/carry.sara: Haskell numbers what it compares
-- (sara has Ints), sara says which events stay.  The same tests hold both.
carryEvents :: Schema -> (Keyword -> Bool) -> Word64 -> [Event] -> [Event]
carryEvents schema keep cut evs0 = filter stays evs
  where
    evs  = sortOn evSeq evs0
    past = filter (\e -> evSeq e <= cut && not (keep (evAttr e))) evs
    stays e = evSeq e > cut || keep (evAttr e) || S.member (evSeq e) left
    left = lastCreates schema past

-- | Of these events (oldest first), the seqs of the last Create of each fact that holds after them.
lastCreates :: Schema -> [Event] -> S.Set Word64
#ifdef SARA_RULES
lastCreates schema past = case Sara.carryKeep (map row past) of
  Right places -> S.fromList [ n | p <- places, Just n <- [M.lookup p seqAt] ]
  Left e       -> error ("the sara carry rule: " ++ show e)   -- 'carry' then leaves the month as it was
  where
    seqAt  = M.fromList (zip [1 ..] (map evSeq past))
    attrs  = number (map evAttr past)
    values = number (map evVal past)
    number xs = M.fromList (zip (S.toList (S.fromList xs)) [0 :: Integer ..])
    -- an attribute is odd when it has cardinality many
    attr a = 2 * (attrs M.! a) + (if manyIn schema a then 1 else 0)
    row e = ( if evKind e == KCreate then 1 else 2
            , toInteger (evId e), attr (evAttr e), values M.! evVal e )
#else
lastCreates schema past = S.fromList [ n | (f, n) <- M.toList lastCreate, f `S.member` held ]
  where
    held = forwardFacts schema past
    lastCreate = M.fromList [ ((evId e, evAttr e, evVal e), evSeq e) | e <- past, evKind e == KCreate ]
#endif
