-- SPDX-License-Identifier: BlueOak-1.0.0
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StandaloneDeriving #-}
{-# OPTIONS_GHC -Wno-orphans #-}
-- |
-- Module      : Hosigraph.Abi.Codec
-- Description : Between EDN and hosigraph's public 0.3 types.  No numeric entity id crosses this module.
module Hosigraph.Abi.Codec
  ( -- * The arguments of each operation
    decWrite, decBatches, decIds, decId, decDir, decQueries, decHighest, decHighestIn, decIndexPage, decMigrationPlan
  , decErasures, decCleanOptions, decFreezeOptions
    -- * The answers that are not one instance
  , encWriteResult, encTrace, errorKind, conflictMessage
  , encEraseReport, encCleanReport, encFreezeReport, encPlaces, encKeyedPlaces, encIndexPage
  ) where

import qualified Data.Map.Strict as M
import           Data.Text (Text)
import qualified Data.Text as T
import           Data.Time.Clock (UTCTime)
import           Data.Time.Clock.POSIX (posixSecondsToUTCTime)
import           GHC.Generics (Generic)

import qualified Hosigraph as P
import           Hosigraph.Internal.Event (kindName)
import           Hosigraph.Internal.Manifest (FileEntry(..))
import           Hosigraph.Internal.Probe (Probe(..))
import           Setu.Codec
import           Takka.Edn (Edn(..), renderEdn)
import           Takka.Syntax (parseRulesText)
import           Takka.Types (Keyword(..))

deriving instance Generic P.Stats
deriving instance Generic P.MigrationStatus
deriving instance Generic P.BackupDone
deriving instance Generic P.LookupTrace
deriving instance Generic FileEntry

-- ---------------------------------------------------------------------------
-- In

-- | The migration mode: @Nothing@ is numeric-preserving compatibility migration, @Just ids@ assigns
-- host-provided public ids.
decMigrationPlan :: Edn -> Either Text (Maybe [P.Id])
decMigrationPlan e = case e of
  EVec [EKw "preserve-numeric"] -> Right Nothing
  EVec [EKw "provided", EVec xs] -> Just <$> mapM fromEdn xs
  _                             -> Left "not a primary-id migration mode"

-- | A public id is exactly the host primary-key value: a string or a UUID.
instance FromEdn P.Id where
  fromEdn e = case e of
    EStr t    -> Right (P.IdStr t)
    EUuid a b -> Right (P.IdUuid a b)
    _         -> Left "not a public id"

instance ToEdn P.Id where
  toEdn i = case i of
    P.IdStr t    -> EStr t
    P.IdUuid a b -> EUuid a b

-- | @[:holds id attr value]@, @[:lacks id attr value]@ or @[:unset id attr]@.
instance FromEdn P.Cond where
  fromEdn e = case e of
    EVec [EKw "holds", i, a, v] -> P.Holds <$> fromEdn i <*> fromEdn a <*> fromEdn v
    EVec [EKw "lacks", i, a, v] -> P.Lacks <$> fromEdn i <*> fromEdn a <*> fromEdn v
    EVec [EKw "unset", i, a]    -> P.Unset <$> fromEdn i <*> fromEdn a
    _                           -> Left "not a condition"

instance ToEdn P.Cond where
  toEdn c = case c of
    P.Holds i a v -> EVec [EKw "holds", toEdn i, toEdn a, toEdn v]
    P.Lacks i a v -> EVec [EKw "lacks", toEdn i, toEdn a, toEdn v]
    P.Unset i a   -> EVec [EKw "unset", toEdn i, toEdn a]

-- | A public value.  Outside positions whose type is already a reference, references are tagged as
-- @[:hosi/ref id]@; an erased or otherwise unnameable target is @[:hosi/unresolved]@.  Other vectors
-- are tuple values.
instance FromEdn P.Value where
  fromEdn e = case e of
    EInt _   -> P.VInt <$> fromEdn e
    EFloat d -> Right (P.VDouble d)
    EStr t   -> Right (P.VStr t)
    EBool b  -> Right (P.VBool b)
    EKw k    -> Right (P.VKw (Keyword k))
    EUuid a b -> Right (P.VUuid a b)
    EVec [EKw "hosi/ref", x] -> P.VRef . P.Resolved <$> fromEdn x
    EVec [EKw "hosi/unresolved"] -> Right (P.VRef P.Unresolved)
    EVec [EKw "hosi/tuple", EVec xs] -> P.VTuple <$> mapM part xs
    EVec xs  -> P.VTuple <$> mapM part xs
    _        -> Left "not a value"
    where
      part ENil = Right Nothing
      part x    = Just <$> fromEdn x

instance ToEdn P.Value where
  toEdn v = case v of
    P.VInt n    -> toEdn n
    P.VDouble d -> EFloat d
    P.VStr t    -> EStr t
    P.VBool b   -> EBool b
    P.VKw k     -> toEdn k
    P.VTuple xs ->
      let parts = map (maybe ENil toEdn) xs
      in case parts of
        EKw tag : _ | reservedTupleHead tag ->
          EVec [EKw "hosi/tuple", EVec parts]
        EStr tag : _ | reservedTupleHead (T.dropWhile (== ':') tag) ->
          EVec [EKw "hosi/tuple", EVec parts]
        _ -> EVec parts
    P.VUuid a b -> EUuid a b
    P.VRef (P.Resolved i) -> EVec [EKw "hosi/ref", toEdn i]
    P.VRef P.Unresolved   -> EVec [EKw "hosi/unresolved"]

reservedTupleHead :: Text -> Bool
reservedTupleHead tag = tag `elem` ["hosi/ref", "hosi/unresolved", "hosi/tuple", "pull"]

-- | A bare string or UUID names an existing entity; @[:tmp n]@ is a batch-local placeholder.
instance FromEdn P.Ref where
  fromEdn e = case e of
    EVec [EKw "tmp", n] -> P.NewEntity <$> fromEdn n
    _                   -> P.Entity <$> fromEdn e

-- | A value is a literal; @[:ref r]@ is a reference.
instance FromEdn P.WriteValue where
  fromEdn e = case e of
    EVec [EKw "ref", r] -> P.RefTo <$> fromEdn r
    _                   -> P.Lit <$> fromEdn e

-- | @[:create ref attr val]@ or @[:delete ref attr val]@.
instance FromEdn P.Op where
  fromEdn e = case e of
    EVec [EKw "create", r, a, v] -> P.Create <$> fromEdn r <*> fromEdn a <*> fromEdn v
    EVec [EKw "delete", r, a, v] -> P.Delete <$> fromEdn r <*> fromEdn a <*> fromEdn v
    _                            -> Left "not a write operation"

instance FromEdn P.Input where
  fromEdn e = case e of
    EVec [EKw "scalar", v] -> P.InScalar <$> fromEdn v
    EVec [EKw "coll", vs]  -> P.InColl <$> fromEdn vs
    EVec [EKw "rel", rows] -> P.InRel <$> fromEdn rows
    EVec [EKw "rules", EStr t] -> case parseRulesText t of
      Left err -> Left (T.pack ("rules: " ++ err))
      Right _  -> Right (P.InRulesEdn t)
    _                      -> Left "not an input"

instance FromEdn P.ResultColumn where
  fromEdn e = case e of
    EKw "raw"              -> Right P.RRaw
    EKw "entity"           -> Right P.REntity
    EKw "pull"             -> Right P.RPull
    EVec [EKw "raw"]       -> Right P.RRaw
    EVec [EKw "entity"]    -> Right P.REntity
    EVec [EKw "attr", a]   -> P.RAttr <$> fromEdn a
    EVec [EKw "pull"]      -> Right P.RPull
    _                      -> Left "not a result column"

-- | The value under a key of the arguments (a missing key is nil).
field :: Text -> Edn -> Edn
field k e = case e of
  EMap ps -> maybe ENil id (lookup (EKw k) ps)
  _       -> ENil

-- | The batch, and the conditions it waits for (@:when@ may be left out, or nil: none).
decWrite :: Edn -> Either Text ([P.Cond], [P.Op])
decWrite e = do
  ops <- fromEdn (field "ops" e)
  conds <- case field "when" e of
    ENil -> Right []
    c    -> fromEdn c
  Right (conds, ops)

-- | What a @:conflict@ says: the conditions that did not hold, as EDN text.
conflictMessage :: [P.Cond] -> Text
conflictMessage = renderEdn . toEdn

decBatches :: Edn -> Either Text [[P.Op]]
decBatches = fromEdn . field "batches"

decIds :: Edn -> Either Text [P.Id]
decIds = fromEdn . field "ids"

decId :: Edn -> Either Text P.Id
decId = fromEdn . field "id"

decDir :: Edn -> Either Text FilePath
decDir = fmap T.unpack . fromEdn . field "dir"

-- | What to erase.  Times are milliseconds since the POSIX epoch; @span@ names two public ids in
-- creation order, preserving the capability of the raw numeric range without exposing it.
instance FromEdn P.Erasure where
  fromEdn e = case e of
    EVec [EKw "ids", is]       -> P.EraseIds <$> fromEdn is
    EVec [EKw "span", lo, hi]  -> P.EraseRange <$> fromEdn lo <*> fromEdn hi
    EVec [EKw "between", a, b] -> P.EraseBetween <$> time a <*> time b
    EVec [EKw "owned-by", attrs, owners] ->
      (\as os -> P.EraseOwnedBy as os Nothing) <$> fromEdn attrs <*> fromEdn owners
    EVec [EKw "owned-through", levels, owners] ->
      P.EraseOwnedThrough <$> fromEdn levels <*> fromEdn owners
    EVec [EKw "owned-by-between", attrs, owners, a, b] ->
      (\as os from to -> P.EraseOwnedBy as os (Just (from, to))) <$> fromEdn attrs <*> fromEdn owners <*> time a <*> time b
    _ -> Left "not an erasure"
    where
      time :: Edn -> Either Text UTCTime
      time x = (\ms -> posixSecondsToUTCTime (fromInteger ms / 1000)) <$> fromEdn x

decErasures :: Edn -> Either Text [P.Erasure]
decErasures = fromEdn . field "erasures"

-- | The arguments of @clean@ may be left out altogether; so may @:max-chunks@.
decCleanOptions :: Edn -> Either Text P.CleanOptions
decCleanOptions e = do
  n <- fromEdn (field "max-chunks" e)
  pure P.defaultCleanOptions { P.coMaxChunks = maybe (P.coMaxChunks P.defaultCleanOptions) id n }

-- | The attribute, where to start (@:after@ may be left out, or nil: from the top) and how many.
decHighest :: Edn -> Either Text (Keyword, Maybe (P.Value, P.Id), Int)
decHighest e = do
  a <- fromEdn (field "attr" e)
  n <- fromEdn (field "limit" e)
  after <- decIndexCursor (field "after" e)
  pure (a, (\c -> (P.cursorValue c, P.cursorId c)) <$> after, n)

decIndexCursor :: Edn -> Either Text (Maybe P.IndexCursor)
decIndexCursor ENil = Right Nothing
decIndexCursor p = Just <$> (P.IndexCursor <$> fromEdn (field "val" p) <*> fromEdn (field "id" p))

-- | The tuple attribute, the keys, where to start (as for @highest@) and how many.
decHighestIn :: Edn -> Either Text (Keyword, [P.Value], Maybe (P.Value, P.Id), Int)
decHighestIn e = do
  (a, after, n) <- decHighest e
  ks <- fromEdn (field "keys" e)
  Right (a, ks, after, n)

decIndexPage :: Edn -> Either Text (P.IndexSource, Maybe P.IndexCursor, Int)
decIndexPage e = do
  source <- case field "source" e of
    EVec [EKw "attribute", a] -> P.ByAttribute <$> fromEdn a
    EVec [EKw "keys", a, ks] -> P.ByKeys <$> fromEdn a <*> fromEdn ks
    _ -> Left "not an index source"
  after <- decIndexCursor (field "after" e)
  limit <- fromEdn (field "limit" e)
  pure (source, after, limit)

decFreezeOptions :: Edn -> Either Text P.FreezeOptions
decFreezeOptions e = do
  n <- fromEdn (field "max-units" e)
  pure P.defaultFreezeOptions { P.foMaxUnits = maybe (P.foMaxUnits P.defaultFreezeOptions) id n }

decQueries :: Edn -> Either Text [(Text, [P.Input], [P.ResultColumn])]
decQueries e = do
  qs <- fromEdn (field "queries" e)
  traverse query qs
  where
    query :: Edn -> Either Text (Text, [P.Input], [P.ResultColumn])
    query q = do
      txt <- case field "q" q of
        EStr t -> Right t
        _      -> Left "no query text"
      ins <- fromEdn (field "inputs" q)
      cols <- fromEdn (field "columns" q)
      pure (txt, maybe [] id ins, cols)

-- ---------------------------------------------------------------------------
-- Out

-- | The facts of one attribute, as the places they hold in its order: @[{:val 75 :id "user_1"} ...]@.
encPlaces :: [P.Datom] -> Edn
encPlaces ds = EVec [ EMap [(EKw "val", toEdn (P.dV d)), (EKw "id", toEdn (P.dE d))] | d <- ds ]

-- | The facts of a tuple of (key, order) as places: @[{:key k :val order :id e} ...]@.
encKeyedPlaces :: [P.Datom] -> Edn
encKeyedPlaces ds =
  EVec [ EMap [(EKw "key", toEdn k), (EKw "val", toEdn o), (EKw "id", toEdn (P.dE d))] | d <- ds, P.VTuple [Just k, Just o] <- [P.dV d] ]

encIndexPage :: P.IndexPage -> Edn
encIndexPage p = EMap
  [ (EKw "entries", EVec (map encEntry (P.pageEntries p)))
  , (EKw "next", maybe ENil (\c -> EMap (place (P.cursorValue c) (P.cursorId c))) (P.pageNext p))
  ]
  where
    place v i = [(EKw "val", toEdn v), (EKw "id", toEdn i)]
    encEntry e = EMap (maybe [] (\k -> [(EKw "key", toEdn k)]) (P.entryKey e) ++ place (P.entryValue e) (P.entryId e))

instance ToEdn P.Kind where
  toEdn = EKw . T.pack . kindName

-- | A 'P.Month' (it is a pair of 'Int's) is written as its text, @"2026-11"@.
instance ToEdn P.Month where
  toEdn = EStr . T.pack . P.showMonth

instance ToEdn P.WriteReport where
  toEdn r = EMap
    [ (EKw "temps", EVec [EVec [toEdn n, toEdn i] | (n, i) <- M.toList (P.wrTemps r)])
    , (EKw "first-seq", toEdn (P.wrFirstSeq r))
    , (EKw "last-seq", toEdn (P.wrLastSeq r))
    , (EKw "sealed", EBool (P.wrSealed r))
    ]

instance ToEdn P.Event where
  toEdn e = EMap
    [ (EKw "seq", toEdn (P.evSeq e))
    , (EKw "kind", toEdn (P.evKind e))
    , (EKw "id", toEdn (P.evId e))
    , (EKw "attr", toEdn (P.evAttr e))
    , (EKw "val", toEdn (P.evVal e))
    ]

instance ToEdn P.Stats where toEdn = genericToEdn defaultStyle
instance ToEdn P.MigrationStatus where toEdn = genericToEdn defaultStyle
instance ToEdn P.BackupDone where toEdn = genericToEdn defaultStyle
instance ToEdn P.LookupTrace where toEdn = genericToEdn defaultStyle

-- | What one chunk answered to a lookup: the chunk's name, what it said, and how many events it found.
instance ToEdn (String, Probe Int) where
  toEdn (name, p) = EMap [(EKw "chunk", toEdn name), (EKw "says", EKw says), (EKw "found", found)]
    where
      says = case p of
        NotStar   -> "not-star"
        LookAlike -> "look-alike"
        Star _    -> "star"
        EmptySky  -> "empty-sky"
      found = case p of
        Star n -> toEdn n
        _      -> ENil

instance ToEdn P.ChunkSummary where
  toEdn c = EMap
    [ (EKw "name", toEdn (P.csName c)), (EKw "tier", toEdn (P.csTier c))
    , (EKw "kind", toEdn (P.csKind c)), (EKw "month", toEdn (P.csMonth c))
    , (EKw "events", toEdn (P.csEvents c)), (EKw "ids", toEdn (P.csIds c))
    , (EKw "min-seq", toEdn (P.csMinSeq c)), (EKw "max-seq", toEdn (P.csMaxSeq c))
    , (EKw "hash", toEdn (P.csHash c)) ]

instance ToEdn P.SealReport where
  toEdn r = EMap
    [ (EKw "events", toEdn (P.srEvents r))
    , (EKw "generation", toEdn (P.srGeneration r))
    , (EKw "chunks", toEdn (P.srChunks r)) ]

-- | Never written; here because the generic trace instance reaches file metadata in raw types.
instance ToEdn FileEntry where
  toEdn = genericToEdn defaultStyle

instance ToEdn P.Pulled where
  toEdn p = case p of
    P.PScalar v  -> toEdn v
    P.PMany ps   -> toEdn ps
    P.PEntity as -> EMap [(toEdn k, toEdn x) | (k, x) <- as]

instance ToEdn P.Cell where
  toEdn c = case c of
    P.CVal v  -> toEdn v
    P.CPull p -> EVec [EKw "pull", toEdn p]

-- | One answer of @write-many@: @[:ok report]@, or @[:error kind message]@.
encWriteResult :: Either P.HosiError P.WriteReport -> Edn
encWriteResult r = case r of
  Right w -> EVec [EKw "ok", toEdn w]
  Left e  -> let (k, m) = errorKind e in EVec [EKw "error", EKw k, EStr (T.pack m)]

-- | The kind and message that a 'P.HosiError' is told as (also used for the status of a failed call).
errorKind :: P.HosiError -> (Text, String)
errorKind e = case e of
  P.WriteRejected m -> ("write-rejected", m)
  P.WriteUniqueViolation _ _ m -> ("unique-violation", m)
  P.KhanaFailed m   -> ("khana-failed", m)
  P.UncertainWrite m -> ("uncertain-write", m)
  P.Corrupt m       -> ("corrupt", m)
  P.BadArgument m   -> ("bad-argument", m)
  P.WorldBusy m     -> ("world-busy", m)
  P.BackendMissing m -> ("backend-missing", m)
  P.SchemaRefused m -> ("schema-refused", m)

-- | @{:events [...] :trace {...}}@
encTrace :: ([P.Event], P.LookupTrace) -> Edn
encTrace (evs, t) = EMap [(EKw "events", toEdn evs), (EKw "trace", toEdn t)]

encEraseReport :: P.EraseReport -> Edn
encEraseReport r = EMap
  [ (EKw "generation", toEdn (P.erGeneration r)), (EKw "dropped", names (P.erDropped r))
  , (EKw "recorded", names (P.erRecorded r)), (EKw "retracted", toEdn (P.erRetracted r))
  , (EKw "owned", toEdn (P.erOwned r)) ]

-- | A chunk that was rewritten, and the one written in its place (nil: nothing of it was left).
encCleanReport :: P.CleanReport -> Edn
encCleanReport r = EMap
  [ (EKw "rewritten", EVec [ EMap [(EKw "chunk", name old), (EKw "into", maybe ENil name new)] | (old, new) <- P.crRewritten r ])
  , (EKw "skipped", names (P.crSkipped r)), (EKw "records-left", toEdn (P.crRecordsLeft r))
  , (EKw "khana-cleaned", EBool (P.crKhanaCleaned r)), (EKw "khana-rebuilt", EBool (P.crKhanaRebuilt r)) ]

-- | A unit (kind, month) that went cold, and the cold chunk it became (nil: nothing of it was left).
encFreezeReport :: P.FreezeReport -> Edn
encFreezeReport r = EMap
  [ (EKw "frozen", EVec [ EMap [(EKw "kind", toEdn k), (EKw "month", toEdn m), (EKw "into", maybe ENil name new)] | ((k, m), new) <- P.frFrozen r ])
  , (EKw "skipped", EVec [ EMap [(EKw "kind", toEdn k), (EKw "month", toEdn m)] | (k, m) <- P.frSkipped r ]) ]

name :: String -> Edn
name = EStr . T.pack

names :: [String] -> Edn
names = EVec . map name
