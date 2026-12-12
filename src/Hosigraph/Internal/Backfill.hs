-- SPDX-License-Identifier: BlueOak-1.0.0
-- |
-- Module      : Hosigraph.Internal.Backfill
-- Description : Fold events newest first (pure): what an older event may still add, and what it may not.
--
-- The khana is usually built from the oldest event to the newest, and every event is allowed to change what the
-- ones before it made.  Here the events come the other way: the newest first.  Then the rule is turned round:
-- /an older event never overrides a newer one/.  A fact is put in when the newest word about it is a Create, and
-- nothing older may change it.
--
-- This is why a khana built this way can be asked questions before it is done.  An update of an entity whose
-- Create has not been read yet is held as it is, and the entity shows with the facts known so far.  When the
-- Create comes, it only adds what no newer event has already said.
--
-- What the khana holds at any step is a part of what the finished khana will hold, never something else
-- (a fact that is put in is never taken out later).  That is what the tests check: the result of reading
-- newest first, in any steps, is the same as folding oldest first.
--
-- The rules, for one entity and one attribute, reading newest first:
--
-- * __cardinality one__: the first Create read settles the attribute, unless a newer Delete took out exactly that
--   value (then the attribute is settled as /absent/).  Everything older about it is ignored.  A Delete of a
--   value that is not there does nothing, as it does when folding forward.
-- * __cardinality many__: every value is settled by its own newest event, a Create (put in) or a Delete (left out).
--
-- Only this much has to be remembered between steps ('Back'): which attributes are settled, which values were
-- deleted, which values were seen, and how far back the reading has come.  It grows with the events read, not with
-- what is left to read.
--
-- All of this holds only if the events really come newest first.  'backOrder' checks that they do, against how far
-- back the steps before have come, so that a reading out of order stops instead of building a wrong khana.
--
-- /Writes that come while the reading goes on/ ('backForward') are newer than every event still to be read, and newer
-- than every event read so far.  So they are folded the usual way, forward, into the same khana (a Create of a
-- one-valued attribute replaces, a Delete takes out), and they settle what they touch, as the newest word about it:
-- the 'Back' they leave is the one 'backStep' leaves, and an older event read later cannot override them.
module Hosigraph.Internal.Backfill
  ( Fact, Back, emptyBack, backStep, backForward, backOrder
  ) where

import qualified Data.Set as S
import           Data.Word (Word64)

import           Hosigraph.Internal.Event
import           Hosigraph.Internal.Fold (Fact, manyIn)
import           Takka.Types

-- | What is known of the events read so far (all newer than the ones still to come).
data Back = Back
  { bkDecided :: !(S.Set (HosiId, Keyword))   -- ^ cardinality one: the newest word about this attribute has been read
  , bkGone    :: !(S.Set Fact)                -- ^ cardinality one: values a (newer) Delete took out
  , bkSeen    :: !(S.Set Fact)                -- ^ cardinality many: values whose newest event has been read
  , bkOldest  :: !(Maybe Word64)              -- ^ the seq of the oldest event 'backStep' has read: the next ones must be older
  }

emptyBack :: Back
emptyBack = Back S.empty S.empty S.empty Nothing

-- | Whether the newest word about this attribute (of cardinality one) has been read.  Then nothing older about it counts.
--
-- It is asked first, before what the event is, because it is not the only thing that can hold: once the Create of a
-- value a newer Delete took out has been read, that value is in 'bkGone' /and/ its attribute is settled.  Asked in
-- the other order, the value would be found gone, and the attribute settled a second time, by an older event than the
-- one that settled it.  The answer would be the same, but only by luck; asked first, the order says what it means:
-- the newest word wins, and everything after it is older.
settled :: Back -> (HosiId, Keyword) -> Bool
settled b k = S.member k (bkDecided b)

-- | Whether the next events of a newest-first reading come as 'backStep' needs them: in descending seq order, and all
-- older than every event the steps before read.  'Nothing' when they do; otherwise, in words, the first one that does
-- not.  'backStep' itself does not look: an event out of order would let an older word override a newer one, and the
-- khana would be wrong with nothing to show for it, so a caller asks this first and stops.
backOrder :: Back -> [Event] -> Maybe String
backOrder b = go (bkOldest b)
  where
    go _ [] = Nothing
    go below (e : es) = case below of
      Just s | evSeq e >= s ->
        Just ("a backfill reads the events newest first, but event " ++ show (evSeq e)
              ++ " came after event " ++ show s ++ ", which is not newer")
      _ -> go (Just (evSeq e)) es

-- | Take the next events of a newest-first reading.  They must be in descending seq order, and all older than
-- the events of the steps before ('backOrder' says whether they are).  Returns the facts to put in the khana (each is
-- the final word about it, so none is ever taken out), and what to remember.
backStep :: Schema -> Back -> [Event] -> ([Fact], Back)
backStep schema b0 evs = (reverse out, b1)
  where
    (out, b1) = foldl' step ([], b0) evs

    step (acc, b0') e = go (b0' { bkOldest = Just (evSeq e) })
      where
        f@(i, a, _) = (evId e, evAttr e, evVal e)
        settle b = b { bkDecided = S.insert (i, a) (bkDecided b) }
        go b
          -- cardinality many: each value goes by its own newest event
          | manyIn schema a = case evKind e of
              KDelete -> (acc, b { bkSeen = S.insert f (bkSeen b) })
              KCreate
                | S.member f (bkSeen b) -> (acc, b)
                | otherwise             -> (f : acc, b { bkSeen = S.insert f (bkSeen b) })
          -- cardinality one: once the newest word is read, nothing older counts, whatever it is
          | settled b (i, a) = (acc, b)
          | otherwise = case evKind e of
              KDelete -> (acc, b { bkGone = S.insert f (bkGone b) })
              KCreate
                | S.member f (bkGone b) -> (acc, settle b)    -- settled: taken out
                | otherwise             -> (f : acc, settle b)

-- | Remember events that are /newer/ than everything read so far (writes that came while the reading goes on), in
-- ascending seq order.  The caller folds them forward into the khana itself (a Create replaces or adds, a Delete takes
-- out); this says what they settle, so that no older event read later overrides them:
--
-- * __cardinality one__: a Create settles the attribute (its value is the newest word).  A Delete of a value takes out
--   that value if it is the one held (then the attribute stays settled, as absent); if the attribute is not settled yet,
--   the value is remembered as taken out, and an older Create of it, read later, is kept out.
-- * __cardinality many__: the value is settled either way.
--
-- This is exactly what 'backStep' remembers for the same events: only what goes into the khana differs (here the
-- newer word wins, there the older one is ignored), and that is the caller's.  They do not move 'bkOldest': they are
-- newer than every event the reading has still to read.
backForward :: Schema -> Back -> [Event] -> Back
backForward schema = foldl' step
  where
    step b e
      | manyIn schema a = b { bkSeen = S.insert f (bkSeen b) }
      | otherwise = case evKind e of
          KCreate -> b { bkDecided = S.insert (i, a) (bkDecided b) }
          KDelete
            | settled b (i, a) -> b
            | otherwise        -> b { bkGone = S.insert f (bkGone b) }
      where f@(i, a, _) = (evId e, evAttr e, evVal e)
