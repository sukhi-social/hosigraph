-- SPDX-License-Identifier: BlueOak-1.0.0
{-# LANGUAGE OverloadedStrings #-}
-- |
-- Module      : Hosigraph.Migration
-- Description : Narrow migration helpers for adding host primary ids to pre-primary-id worlds.
--
-- This module is intentionally small: it counts live entities missing the configured primary key,
-- and can assign generated primary ids to them.  It uses 'Hosigraph.Internal.Raw' internally, but does
-- not make callers handle internal ids.
module Hosigraph.Migration
  ( MigrationStatus(..)
  , migrationStatus
  , migrateMissingPrimaryIds
  , migrateMissingPrimaryIdsProvided
  , migrateMissingPrimaryIdsAsNumericStrings
  ) where

import           Control.Exception (throwIO)
import           Control.Monad (forM_)
import           Data.IORef (readIORef)
import qualified Data.Map.Strict as M
import qualified Data.Text as Tx

import qualified Hosigraph.Internal.Raw as Raw
import           Hosigraph.Khana (khanaDatoms, metaEntity)
import qualified Takka.Types as T

data MigrationStatus = MigrationStatus
  { msEntities :: Int  -- ^ live entities that have at least one fact
  , msMissing  :: Int  -- ^ live entities without the configured primary id
  } deriving (Eq, Show)

entityAttrs :: Raw.Hosi -> IO (M.Map Raw.HosiId [T.Keyword])
entityAttrs h = do
  conn <- readIORef (Raw.hKhana h)
  ds <- khanaDatoms conn
  pure (M.fromListWith (++) [ (T.dE d, [T.dA d]) | d <- ds, T.dE d /= metaEntity ])

requirePrimaryKey :: Raw.Hosi -> IO Raw.PrimaryKey
requirePrimaryKey h = case Raw.hcPrimaryKey (Raw.hCfg h) of
  Nothing -> throwIO (Raw.BadArgument "migration requires hcPrimaryKey in the raw HosiConfig")
  Just pk -> pure pk

-- | Count live entities and how many still lack the configured primary id.
migrationStatus :: Raw.Hosi -> IO MigrationStatus
migrationStatus h = do
  pk <- requirePrimaryKey h
  entities <- entityAttrs h
  let missing = M.size (M.filter (notElem (Raw.pkAttr pk)) entities)
  pure (MigrationStatus (M.size entities) missing)

-- | Assign a generated primary id to every live entity that lacks one.  The generator action is run
-- once per missing entity; duplicates are rejected by the normal primary-key rules.  Writes are made
-- in batches, and the returned status is measured after migration.
migrateMissingPrimaryIds :: Raw.Hosi -> IO T.Value -> IO MigrationStatus
migrateMissingPrimaryIds h generate = do
  pk <- requirePrimaryKey h
  entities <- entityAttrs h
  let missing = M.keys (M.filter (notElem (Raw.pkAttr pk)) entities)
  values <- mapM (const generate) missing
  forM_ (chunksOf 500 (zip missing values)) $ \batch ->
    Raw.write h [ Raw.Create (Raw.Id i) (Raw.pkAttr pk) (Raw.Lit v) | (i, v) <- batch ]
  migrationStatus h

-- | Assign caller-provided primary ids to live entities that lack one, in ascending internal
-- creation order (the order is deterministic; the numeric ids themselves are not exposed).  Fewer
-- ids than missing entities migrate a prefix and the call may be repeated; more ids than
-- missing entities are refused.  Writes are made in batches, and the returned status is measured
-- after migration.
migrateMissingPrimaryIdsProvided :: Raw.Hosi -> [T.Value] -> IO MigrationStatus
migrateMissingPrimaryIdsProvided h values = do
  pk <- requirePrimaryKey h
  let good v = case (Raw.pkType pk, v) of
        (T.TString, T.VStr _)    -> True
        (T.TUuid,   T.VUuid _ _) -> True
        _                        -> False
  if not (all good values)
    then throwIO (Raw.BadArgument "a provided migration id does not have the primary key type")
    else pure ()
  entities <- entityAttrs h
  let missing = M.keys (M.filter (notElem (Raw.pkAttr pk)) entities)
  if length values > length missing
    then throwIO (Raw.BadArgument "more migration ids were provided than entities missing primary ids")
    else pure ()
  forM_ (chunksOf 500 (zip missing values)) $ \batch ->
    Raw.write h [ Raw.Create (Raw.Id i) (Raw.pkAttr pk) (Raw.Lit v) | (i, v) <- batch ]
  migrationStatus h

-- | Compatibility migration for pre-primary-id users whose public application ids were the numeric
-- hosigraph ids: keep those numbers as decimal string public ids.  No numeric id crosses the API;
-- the conversion happens inside the migration.  The configured primary key has to be a string key.
migrateMissingPrimaryIdsAsNumericStrings :: Raw.Hosi -> IO MigrationStatus
migrateMissingPrimaryIdsAsNumericStrings h = do
  pk <- requirePrimaryKey h
  if Raw.pkType pk /= T.TString
    then throwIO (Raw.BadArgument "numeric-string migration requires a string primary key")
    else pure ()
  entities <- entityAttrs h
  let missing = M.keys (M.filter (notElem (Raw.pkAttr pk)) entities)
  forM_ (chunksOf 500 missing) $ \batch ->
    Raw.write h [ Raw.Create (Raw.Id i) (Raw.pkAttr pk) (Raw.Lit (T.VStr (Tx.pack (show i)))) | i <- batch ]
  migrationStatus h

chunksOf :: Int -> [a] -> [[a]]
chunksOf n xs
  | n <= 0 = [xs]
  | otherwise = case splitAt n xs of
      ([], _) -> []
      (ys, rest) -> ys : chunksOf n rest
