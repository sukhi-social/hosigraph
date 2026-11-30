-- SPDX-License-Identifier: BlueOak-1.0.0
-- | Ordered reads of the current facts. Use "Hosigraph" for Datalog and entity lookup.
module Hosigraph.Read
  ( IndexSource(..), IndexCursor(..), IndexEntry(..), IndexPage(..), indexPage
  ) where

import Control.Exception (ErrorCall(..), throwIO)
import Data.Maybe (listToMaybe)

import Hosigraph.Internal.Raw
  ( Datom(..), Hosi, HosiError(..), HosiId, Keyword, Value(..), highest, highestIn )

-- | The attribute to walk, or a derived @(key, order)@ tuple and the selected keys.
-- For 'ByKeys' the order component must be a long.
data IndexSource
  = ByAttribute Keyword
  | ByKeys Keyword [Value]
  deriving (Eq, Show)

-- | An exclusive position in decreasing order of value, then entity ID.
data IndexCursor = IndexCursor
  { cursorValue :: Value
  , cursorId    :: HosiId
  } deriving (Eq, Show)

-- | A position in the index, with a key for a 'ByKeys' read.
data IndexEntry = IndexEntry
  { entryId    :: HosiId
  , entryValue :: Value
  , entryKey   :: Maybe Value
  } deriving (Eq, Show)

data IndexPage = IndexPage
  { pageEntries :: [IndexEntry]
  , pageNext    :: Maybe IndexCursor
  } deriving (Eq, Show)

-- | Read the highest entries from one index, or merge the highest entries of
-- the selected keys. Give 'pageNext' to a later call with the same source.
-- 'Nothing' in the returned cursor means the source was exhausted on this read.
-- The page observes the current khana; a later page may see intervening writes.
-- Each entry names a fact; an entity with several values may occur more than once.
indexPage :: Hosi -> IndexSource -> Maybe IndexCursor -> Int -> IO IndexPage
indexPage h source after limit
  | limit < 1 || limit >= maxBound - 1 =
      throwIO (BadArgument "indexPage: the limit must be positive and leave room for lookahead")
  | otherwise = do
      let place = (\c -> (cursorValue c, cursorId c)) <$> after
          count = limit + 1
      ds <- case source of
        ByAttribute a -> highest h a place count
        ByKeys a keys -> highestIn h a keys place count
      let (shown, more) = splitAt limit ds
      entries <- traverse entry shown
      let next = if null more then Nothing
                 else (\e -> IndexCursor (entryValue e) (entryId e)) <$> listToMaybe (reverse entries)
      pure (IndexPage entries next)
  where
    entry d = case source of
      ByAttribute _ -> pure (IndexEntry (dE d) (dV d) Nothing)
      ByKeys _ _ -> case dV d of
        VTuple [Just key, Just order] -> pure (IndexEntry (dE d) order (Just key))
        _ -> throwIO (ErrorCall "indexPage: expected a complete key and order tuple")
