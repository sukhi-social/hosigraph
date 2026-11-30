-- SPDX-License-Identifier: BlueOak-1.0.0
-- |
-- Module      : Hosigraph.Lru
-- Description : A small bounded map that forgets what was used longest ago.
--
-- Pure, so it can sit in an @IORef@.  Every entry carries the tick of its last use, and a second map
-- from ticks to keys gives the oldest one; a hit, an insert and an eviction are each O(log n).
module Hosigraph.Lru
  ( Lru, emptyLru, clearLru, lookupLru, insertLru, lruKeys
  ) where

import qualified Data.List as List
import qualified Data.Map.Strict as M
import           Data.Word (Word64)

data Entry v = Entry !Word64 v

data Lru k v = Lru
  { lruBound :: !(Maybe Int)             -- ^ 'Nothing': no bound; 0 or less: keeps nothing
  , lruTick  :: !Word64
  , lruByKey :: !(M.Map k (Entry v))
  , lruByUse :: !(M.Map Word64 k)        -- ^ the same keys, oldest use first (empty when there is no bound)
  }

emptyLru :: Maybe Int -> Lru k v
emptyLru bound = Lru bound 0 M.empty M.empty

-- | Forget everything; the bound stays.
clearLru :: Lru k v -> Lru k v
clearLru = emptyLru . lruBound

-- | The keys that are kept, in key order.  Asking is not a use.
lruKeys :: Lru k v -> [k]
lruKeys = M.keys . lruByKey

-- | The values that are kept for these keys.  Each one found counts as used.
lookupLru :: Ord k => [k] -> Lru k v -> (Lru k v, M.Map k v)
lookupLru keys lru0 = List.foldl' one (lru0, M.empty) keys
  where
    one (lru, found) k = case M.lookup k (lruByKey lru) of
      Nothing -> (lru, found)
      Just (Entry used v) ->
        let lru' = case lruBound lru of
              Nothing -> lru                       -- nothing is ever evicted, so the order is not kept
              Just _  -> place k v (lru { lruByUse = M.delete used (lruByUse lru) })
        in (lru', M.insert k v found)

-- | Keep these, each as just used, then evict the oldest until the bound holds.
insertLru :: Ord k => [(k, v)] -> Lru k v -> Lru k v
insertLru pairs lru0 = case lruBound lru0 of
  Nothing -> lru0 { lruByKey = List.foldl' (\m (k, v) -> M.insert k (Entry 0 v) m) (lruByKey lru0) pairs }
  Just n | n <= 0 -> lru0
         | otherwise -> List.foldl' (one n) lru0 pairs
  where
    one n lru (k, v) =
      let without = case M.lookup k (lruByKey lru) of
            Nothing             -> lru
            Just (Entry used _) -> lru { lruByUse = M.delete used (lruByUse lru) }
      in evict n (place k v without)
    evict n lru
      | M.size (lruByKey lru) <= n = lru
      | otherwise = case M.minViewWithKey (lruByUse lru) of
          Nothing -> lru
          Just ((_, oldest), rest) -> lru { lruByKey = M.delete oldest (lruByKey lru), lruByUse = rest }

-- | Put a key at the new end of the order.  Its old place, if any, is already gone from 'lruByUse'.
place :: Ord k => k -> v -> Lru k v -> Lru k v
place k v lru =
  let t = lruTick lru + 1
  in lru { lruTick = t, lruByKey = M.insert k (Entry t v) (lruByKey lru), lruByUse = M.insert t k (lruByUse lru) }
