-- SPDX-License-Identifier: BlueOak-1.0.0
{-# LANGUAGE OverloadedStrings #-}
-- |
-- Module      : Hosigraph
-- Description : The 0.3 public API: host primary ids by default.
module Hosigraph
  ( -- * Opening
    Hosi, HosiConfig(..), PrimaryKey(..), defaultConfig, openHosi, openHosiWith, openHosiShared, closeHosi, withHosi
  , KhanaRuntime, newKhanaRuntime, closeKhanaRuntime, KhanaBackend(..), khanaRust, khanaIsRust, RacketPaths(..), defaultReaders, racketPathsUnder, racketPathsIn, racketPathsHome, racketPathsBundle, Tokenizer(..), newKhanaRuntimeWith
    -- * Public values and references
  , Id(..), Ref(..), RefTarget(..), Value(..), WriteValue(..), Op(..), WriteReport(..)
    -- * Writing
  , write, writeMany, Cond(..), writeIf
    -- * Erasing
  , Erasure(..), EraseReport(..), erase
    -- * Reading
  , getEntity, getEntities, getEntitiesBy, entityExists
  , Datom(..), highest, highestIn
  , IndexSource(..), IndexCursor(..), IndexEntry(..), IndexPage(..), indexPage
    -- * Querying
  , Input(..), ResultColumn(..), Pulled(..), Cell(..), query, queryMany, queryCells, queryCellsMany
    -- * Reading the past
  , Event(..), Kind(..), history, historyTrace, LookupTrace(..), Probe(..), probeSays
    -- * Maintenance
  , SealReport(..), ChunkSummary(..), seal, rebuildKhana, verify
  , Stats(..), stats, BackupDone(..), backup
  , CleanOptions(..), defaultCleanOptions, CleanReport(..), clean
  , FreezeOptions(..), defaultFreezeOptions, FreezeReport(..), freeze
  , CarryOptions(..), defaultCarryOptions, CarryReport(..), carry
  , Month, showMonth
    -- * Migration
  , Mig.MigrationStatus(..), migrationStatus, migrateMissingPrimaryIds, migrateMissingPrimaryIdsProvided, migrateMissingPrimaryIdsAsNumericStrings
    -- * Backfill snapshots
  , Coverage(..), cvQueryable, BackfillStage(..), Snapshot, closeSnapshot, backfillSince
  , snapshotGetEntity, snapshotGetEntities, snapshotEntityExists, snapshotQuery, snapshotQueryMany, snapshotQueryCells, snapshotQueryCellsMany
    -- * Live backfill (experimental): read the past newest first while writes go on, then swap it in
  , LiveBackfill, startLiveBackfill, liveBackfillStep, liveSnapshot, liveBackfillCoverage, liveBackfillWhole
  , swapInBackfill, abandonLiveBackfill, abandonLiveBackfillOf
    -- * Re-exported schema vocabulary
  , Keyword(..), Schema, attr, ref, many, identity, uniqueValue, tuple, fulltext, ValueType(..)
  , HosiError(..)
  ) where

import           Control.Exception (bracket, throwIO)
import           Control.Monad (forM_, unless, when)
import           Data.IORef
import           Data.Int (Int64)
import           Data.List (nub)
import qualified Data.Map.Strict as M
import           Data.Maybe (fromMaybe)
import           Data.Word (Word64)
import           Data.Time.Clock (UTCTime)
import qualified Data.Text as Tx

import qualified Hosigraph.Internal.Raw as Raw
import           Takka.Edn (Edn(..), readEdn, renderEdn, ednToValue)
import qualified Takka.Syntax as Q
import           Hosigraph.Lru
import           Hosigraph.Internal.Raw (HosiConfig(..), PrimaryKey(..), KhanaBackend(..), khanaRust, khanaIsRust, RacketPaths(..), defaultReaders, racketPathsUnder, racketPathsIn, racketPathsHome, racketPathsBundle, Tokenizer(..), KhanaRuntime, HosiError(..), Kind(..), LookupTrace(..), Probe(..), probeSays, Stats(..), BackupDone(..), CleanOptions(..), defaultCleanOptions, CleanReport(..), FreezeOptions(..), defaultFreezeOptions, FreezeReport(..), CarryOptions(..), defaultCarryOptions, CarryReport(..), Month, showMonth, Coverage(..), cvQueryable, BackfillStage(..))
import           Takka.Types (Keyword(..), Schema, ValueType(..), AttrSchema(..), attr, ref, many, identity, uniqueValue, tuple, fulltext)
import qualified Takka.Types as T
import           Hosigraph.Internal.Manifest (ChunkEntry(..))
import qualified Hosigraph.Internal.Khana as K
import qualified Hosigraph.Migration as Mig

-- | The host-owned primary id: a string or a UUID, according to 'hcPrimaryKey'.
data Id = IdStr !Tx.Text | IdUuid !Word64 !Word64 deriving (Eq, Ord, Show)

-- | How a public write names an entity.
data Ref = Entity !Id | NewEntity !Int deriving (Eq, Show)

-- | The target of a reference read back from the database.  'Unresolved' hides an internal id whose
-- public name cannot be recovered (usually because its entity was erased, or because a migration is unfinished).
data RefTarget = Resolved !Id | Unresolved deriving (Eq, Show)

-- | A public value.  References are explicit and never bare numeric ids.
data Value
  = VInt    !Int64
  | VDouble !Double
  | VStr    !Tx.Text
  | VBool   !Bool
  | VKw     !Keyword
  | VTuple  ![Maybe Value]
  | VUuid   !Word64 !Word64
  | VRef    !RefTarget
  deriving (Eq, Show)

-- | A value accepted by a write.  A reference is not a literal.
data WriteValue = Lit !Value | RefTo !Ref deriving (Eq, Show)

-- | A public write operation.
data Op = Create !Ref !Keyword !WriteValue | Delete !Ref !Keyword !WriteValue deriving (Eq, Show)

data WriteReport = WriteReport
  { wrTemps    :: M.Map Int Id
  , wrFirstSeq :: Word64
  , wrLastSeq  :: Word64
  , wrSealed   :: Bool
  } deriving Show

-- | A public Hosi is the raw database plus the reverse positive id cache.  The forward cache lives in Raw.
data Hosi = Hosi
  { hRaw     :: Raw.Hosi
  , hIdsBack :: IORef (Lru Raw.HosiId Id)
  }

publicHosi :: Raw.Hosi -> IO Hosi
publicHosi r = Hosi r <$> newIORef (emptyLru (hcPrimaryIdCacheEntries (Raw.hCfg r)))

openHosi :: PrimaryKey -> FilePath -> Schema -> IO Hosi
openHosi pk = openHosiWith defaultConfig { hcPrimaryKey = Just pk }

openHosiWith :: HosiConfig -> FilePath -> Schema -> IO Hosi
openHosiWith cfg dir schema = do
  requirePrimaryKeyConfig cfg
  Raw.openHosiWith cfg dir schema >>= publicHosi

openHosiShared :: KhanaRuntime -> HosiConfig -> FilePath -> Schema -> IO Hosi
openHosiShared rt cfg dir schema = do
  requirePrimaryKeyConfig cfg
  Raw.openHosiShared rt cfg dir schema >>= publicHosi

closeHosi :: Hosi -> IO ()
closeHosi = Raw.closeHosi . hRaw

withHosi :: PrimaryKey -> FilePath -> Schema -> (Hosi -> IO a) -> IO a
withHosi pk dir schema f = bracket (openHosi pk dir schema) closeHosi f

newKhanaRuntime :: KhanaBackend -> IO KhanaRuntime
newKhanaRuntime = Raw.newKhanaRuntime

closeKhanaRuntime :: KhanaRuntime -> IO ()
closeKhanaRuntime = Raw.closeKhanaRuntime

newKhanaRuntimeWith :: KhanaBackend -> Maybe Tokenizer -> IO KhanaRuntime
newKhanaRuntimeWith = Raw.newKhanaRuntimeWith

defaultConfig :: HosiConfig
defaultConfig = Raw.defaultConfig

requirePrimaryKeyConfig :: HosiConfig -> IO ()
requirePrimaryKeyConfig cfg = when (Raw.hcPrimaryKey cfg == Nothing) $
  throwIO (Raw.BadArgument "the public Hosigraph API requires hcPrimaryKey; use Hosigraph.Internal.Raw for numeric-id access")

primaryKey :: Hosi -> PrimaryKey
primaryKey h = case Raw.hcPrimaryKey (Raw.hCfg (hRaw h)) of
  Just pk -> pk
  Nothing -> error "Hosigraph public API opened without hcPrimaryKey"

idValue :: Id -> T.Value
idValue i = case i of
  IdStr t -> T.VStr t
  IdUuid a b -> T.VUuid a b

publicIdOf :: T.Value -> Id
publicIdOf v = case v of
  T.VStr t -> IdStr t
  T.VUuid a b -> IdUuid a b
  _ -> error "publicIdOf: primary id value is neither a string nor a UUID"

type ForwardResolver = [T.Value] -> IO [Maybe Raw.HosiId]
type ReverseResolver = [Raw.HosiId] -> IO (M.Map Raw.HosiId Id)

resolveIdsWith :: ForwardResolver -> [Id] -> IO (M.Map Id Raw.HosiId)
resolveIdsWith resolve ids0 = do
  let ids = nub ids0
  found <- resolve (map idValue ids)
  pure (M.fromList [ (i, n) | (i, Just n) <- zip ids found ])

-- | Resolve public ids to internal ids using Raw's lookup-ref path and its positive cache.
resolveIds :: Hosi -> [Id] -> IO (M.Map Id Raw.HosiId)
resolveIds h = resolveIdsWith (Raw.lookupPrimaryIds (hRaw h))

requireIdsWith :: ForwardResolver -> [Id] -> IO (M.Map Id Raw.HosiId)
requireIdsWith resolve ids = do
  found <- resolveIdsWith resolve ids
  case [ i | i <- ids, i `M.notMember` found ] of
    []    -> pure found
    i:_ -> throwIO (Raw.BadArgument ("unknown primary id: " ++ show i))

requireIds :: Hosi -> [Id] -> IO (M.Map Id Raw.HosiId)
requireIds h = requireIdsWith (Raw.lookupPrimaryIds (hRaw h))

reverseIdsCached :: IORef (Lru Raw.HosiId Id) -> PrimaryKey -> ([Raw.HosiId] -> IO [M.Map Keyword [T.Value]]) -> ReverseResolver
reverseIdsCached _ _ _ [] = pure M.empty
reverseIdsCached cache pk fetch ns0 = do
  let ns = nub ns0
  cached <- atomicModifyIORef' cache (lookupLru ns)
  let missing = [ n | n <- ns, n `M.notMember` cached ]
  fresh <- if null missing then pure M.empty else do
    entities <- fetch missing
    let a = Raw.pkAttr pk
        pairs = [ (n, publicIdOf v) | (n, entity) <- zip missing entities, v <- take 1 (M.findWithDefault [] a entity) ]
    atomicModifyIORef' cache (\old -> (insertLru pairs old, ()))
    pure (M.fromList pairs)
  pure (M.union fresh cached)

-- | Resolve internal ids back to public ids.  Positive mappings are cached; primary ids cannot change.
reverseIds :: Hosi -> ReverseResolver
reverseIds h = reverseIdsCached (hIdsBack h) (primaryKey h) (Raw.getEntities (hRaw h))


rawScalar :: Value -> Either String T.Value
rawScalar v = case v of
  VInt n -> Right (T.VInt n)
  VDouble d -> Right (T.VDouble d)
  VStr s -> Right (T.VStr s)
  VBool b -> Right (T.VBool b)
  VKw k -> Right (T.VKw k)
  VTuple xs -> T.VTuple <$> mapM (traverse rawScalar) xs
  VUuid a b -> Right (T.VUuid a b)
  VRef _ -> Left "a reference is not a literal value"

rawRef :: PrimaryKey -> Ref -> Raw.Ref
rawRef pk r = case r of
  NewEntity n -> Raw.Tmp n
  Entity i -> Raw.Lookup (Raw.pkAttr pk) (idValue i)

rawWriteValue :: PrimaryKey -> WriteValue -> Either String Raw.Val
rawWriteValue pk v = case v of
  Lit x -> Raw.Lit <$> rawScalar x
  RefTo r -> Right (Raw.RefTo (rawRef pk r))

rawOp :: PrimaryKey -> Op -> Either String Raw.Op
rawOp pk op = case op of
  Create r a v -> Raw.Create (rawRef pk r) a <$> rawWriteValue pk v
  Delete r a v -> Raw.Delete (rawRef pk r) a <$> rawWriteValue pk v

publicValueOf :: T.Value -> Value
publicValueOf v = case v of
  T.VInt n -> VInt n
  T.VDouble d -> VDouble d
  T.VStr s -> VStr s
  T.VBool b -> VBool b
  T.VKw k -> VKw k
  T.VTuple xs -> VTuple (map (fmap publicValueOf) xs)
  T.VUuid a b -> VUuid a b


collectRefs :: Schema -> Keyword -> T.Value -> [Raw.HosiId]
collectRefs schema a v = case (asType <$> M.lookup a schema, v) of
  (Just TRef, T.VInt n) -> [n]
  (_, T.VTuple xs)
    | parts <- maybe [] asTuple (M.lookup a schema)
    , length parts == length xs ->
        concat [ maybe [] (collectRefs schema part) x | (part, x) <- zip parts xs ]
  _ -> []

convertValue :: Schema -> Keyword -> M.Map Raw.HosiId Id -> T.Value -> Value
convertValue schema a backs v = case (asType <$> M.lookup a schema, v) of
  (Just TRef, T.VInt n) -> VRef (maybe Unresolved Resolved (M.lookup n backs))
  (_, T.VTuple xs)
    | parts <- maybe [] asTuple (M.lookup a schema)
    , length parts == length xs ->
        VTuple (zipWith (\part mx -> fmap (convertValue schema part backs) mx) parts xs)
  _ -> publicValueOf v

convertEntityWith :: Schema -> ReverseResolver -> M.Map Keyword [T.Value] -> IO (M.Map Keyword [Value])
convertEntityWith schema reverse entity = do
  let refs = nub [ n | (a, vs) <- M.toList entity, v <- vs, n <- collectRefs schema a v ]
  backs <- reverse refs
  pure (M.mapWithKey (\a vs -> map (convertValue schema a backs) vs) entity)

convertEntity :: Hosi -> M.Map Keyword [T.Value] -> IO (M.Map Keyword [Value])
convertEntity h = convertEntityWith (Raw.hSchema (hRaw h)) (reverseIds h)

primaryValueFor :: PrimaryKey -> [Op] -> Int -> Maybe T.Value
primaryValueFor pk ops n = listToMaybe
  [ tv | Create (NewEntity n') a' (Lit v) <- ops, n' == n, a' == Raw.pkAttr pk, Right tv <- [rawScalar v] ]

reportOf :: PrimaryKey -> [Op] -> Raw.WriteReport -> WriteReport
reportOf pk ops rr = WriteReport temps (Raw.wrFirstSeq rr) (Raw.wrLastSeq rr) (Raw.wrSealed rr)
  where temps = M.fromList [ (n, publicIdOf v) | (n, _) <- M.toList (Raw.wrTemps rr), Just v <- [primaryValueFor pk ops n] ]

rememberBack :: Hosi -> PrimaryKey -> [Op] -> Raw.WriteReport -> IO ()
rememberBack h pk ops rr = do
  let pairs = [ (i, publicIdOf v) | (n, i) <- M.toList (Raw.wrTemps rr), Just v <- [primaryValueFor pk ops n] ]
  unless (null pairs) $ atomicModifyIORef' (hIdsBack h) (\old -> (insertLru pairs old, ()))

write :: Hosi -> [Op] -> IO WriteReport
write h ops = do
  let pk = primaryKey h
  rawOps <- either (throwIO . Raw.BadArgument) pure (mapM (rawOp pk) ops)
  rr <- Raw.write (hRaw h) rawOps
  rememberBack h pk ops rr
  pure (reportOf pk ops rr)

writeMany :: Hosi -> [[Op]] -> IO [Either HosiError WriteReport]
writeMany h opss = do
  let pk = primaryKey h
      converted = [ (ix, ops, mapM (rawOp pk) ops) | (ix, ops) <- zip [0 ..] opss ]
      valid = [ (ix, ops, raws) | (ix, ops, Right raws) <- converted ]
  rs <- Raw.writeMany (hRaw h) [ raws | (_, _, raws) <- valid ]
  forM_ (zip valid rs) $ \((_, ops, _), r) -> case r of
    Right rr -> rememberBack h pk ops rr
    Left _   -> pure ()
  let good = M.fromList [ (ix, fmap (reportOf pk ops) r) | ((ix, ops, _), r) <- zip valid rs ]
      bad = M.fromList [ (ix, Raw.BadArgument err) | (ix, _, Left err) <- converted ]
  pure [ case (M.lookup ix bad, M.lookup ix good) of
           (Just err, _) -> Left err
           (_, Just r) -> r
           _ -> Left (Raw.BadArgument "writeMany: missing batch result")
       | ix <- [0 .. length opss - 1] ]

-- | A condition over an entity named by public id.  Reference values are explicit 'VRef's, so an
-- ordinary long can never be mistaken for an entity reference.
data Cond
  = Holds Id Keyword Value
  | Lacks Id Keyword Value
  | Unset Id Keyword
  deriving (Eq, Show)

refsInValue :: Value -> [Id]
refsInValue v = case v of
  VRef (Resolved i) -> [i]
  VTuple xs -> concatMap (maybe [] refsInValue) xs
  _ -> []

rawInputValue :: M.Map Id Raw.HosiId -> Value -> Either String T.Value
rawInputValue resolved v = case v of
  VRef Unresolved -> Left "an unresolved reference cannot be written or checked"
  VRef (Resolved i) -> case M.lookup i resolved of
    Just n -> Right (T.VInt n)
    Nothing -> Left "a referenced public id does not exist"
  VTuple xs -> T.VTuple <$> mapM (traverse (rawInputValue resolved)) xs
  _ -> rawScalar v

rawCond :: M.Map Id Raw.HosiId -> Cond -> Either String Raw.Cond
rawCond resolved c = case c of
  Holds i a v -> Raw.Holds (subject i) a <$> rawInputValue resolved v
  Lacks i a v -> Raw.Lacks (subject i) a <$> rawInputValue resolved v
  Unset i a   -> Right (Raw.Unset (subject i) a)
  where
    subject i = case M.lookup i resolved of
      Just n -> n
      Nothing -> error "rawCond: subject missing after requireIds"

writeIf :: Hosi -> [Cond] -> [Op] -> IO (Either [Cond] WriteReport)
writeIf h conds ops = do
  let pk = primaryKey h
      subjects = [ i | Holds i _ _ <- conds ] ++ [ i | Lacks i _ _ <- conds ] ++ [ i | Unset i _ <- conds ]
      refIds = concatMap refsInValue [ v | Holds _ _ v <- conds ] ++ concatMap refsInValue [ v | Lacks _ _ v <- conds ]
  found <- requireIds h (subjects ++ refIds)
  rawConds <- either (throwIO . Raw.BadArgument) pure (mapM (rawCond found) conds)
  rawOps <- either (throwIO . Raw.BadArgument) pure (mapM (rawOp pk) ops)
  result <- Raw.writeIf (hRaw h) rawConds rawOps
  case result of
    Right rr -> do
      rememberBack h pk ops rr
      pure (Right (reportOf pk ops rr))
    Left failed -> pure (Left (alignFailed (zip conds rawConds) failed))

alignFailed :: [(Cond, Raw.Cond)] -> [Raw.Cond] -> [Cond]
alignFailed _ [] = []
alignFailed ((public, raw) : rest) failed@(f : more)
  | raw == f  = public : alignFailed rest more
  | otherwise = alignFailed rest failed
alignFailed [] _ = []

data Datom = Datom
  { dE :: !Id
  , dA :: !Keyword
  , dV :: !Value
  } deriving Show

convertDatoms :: Hosi -> [T.Datom] -> IO [Datom]
convertDatoms h ds = do
  let schema = Raw.hSchema (hRaw h)
      refs = nub (concat [ collectRefs schema (T.dA d) (T.dV d) | d <- ds ])
  subjects <- requireBackIds h (nub (map T.dE ds))
  backs0 <- reverseIds h refs
  let backs = M.union subjects backs0
  pure [ Datom (subjects M.! T.dE d) (T.dA d) (convertValue schema (T.dA d) backs (T.dV d)) | d <- ds ]

-- | The index position of a cursor.  The value's own references have to resolve, or the position is not
-- a fact of the index; the entity it names is only the tie-break inside equal values, so a cursor whose
-- entity is gone still resumes, from the start of the value's run (rows already seen may repeat, none is lost).
rawCursor :: M.Map Id Raw.HosiId -> Maybe (Value, Id) -> Either String (Maybe (T.Value, Raw.HosiId))
rawCursor _ Nothing = Right Nothing
rawCursor resolved (Just (v, i)) = do
  rv <- rawInputValue resolved v
  let e = maybe maxBound id (M.lookup i resolved)
  Right (Just (rv, e))

-- | Walk an attribute in descending order, with a public-id cursor.
highest :: Hosi -> Keyword -> Maybe (Value, Id) -> Int -> IO [Datom]
highest h a cur n = do
  let refs = maybe [] (refsInValue . fst) cur
      cursorId = maybe [] (\(_, i) -> [i]) cur
  found <- resolveIds h (refs ++ cursorId)
  rawCur <- either (throwIO . Raw.BadArgument) pure (rawCursor found cur)
  ds <- Raw.highest (hRaw h) a rawCur n
  convertDatoms h ds

-- | Walk a two-part tuple attribute for selected keys, with public conversion of keys, cursor, ids,
-- and reference values.
highestIn :: Hosi -> Keyword -> [Value] -> Maybe (Value, Id) -> Int -> IO [Datom]
highestIn h a keys cur n = do
  let refs = concatMap refsInValue keys ++ maybe [] (refsInValue . fst) cur
      cursorId = maybe [] (\(_, i) -> [i]) cur
  found <- resolveIds h (refs ++ cursorId)
  rawKeys <- either (throwIO . Raw.BadArgument) pure (mapM (rawInputValue found) keys)
  rawCur <- either (throwIO . Raw.BadArgument) pure (rawCursor found cur)
  ds <- Raw.highestIn (hRaw h) a rawKeys rawCur n
  convertDatoms h ds

-- | The attribute to walk, or a derived @(key, order)@ tuple and the selected keys.
-- For 'ByKeys' the order component must be a long.
data IndexSource
  = ByAttribute Keyword
  | ByKeys Keyword [Value]
  deriving (Eq, Show)

-- | An exclusive position in decreasing order of value, then entity id.
data IndexCursor = IndexCursor
  { cursorValue :: Value
  , cursorId    :: Id
  } deriving (Eq, Show)

-- | A position in the index, with a key for a 'ByKeys' read.
data IndexEntry = IndexEntry
  { entryId    :: Id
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
      throwIO (Raw.BadArgument "indexPage: the limit must be positive and leave room for lookahead")
  | otherwise = do
      let keyIds = concatMap refsInValue sourceKeys
          curIds = maybe [] (\c -> refsInValue (cursorValue c) ++ [cursorId c]) after
      found <- resolveIds h (keyIds ++ curIds)
      rawCur <- either (throwIO . Raw.BadArgument) pure
                (rawCursor found ((\c -> (cursorValue c, cursorId c)) <$> after))
      rawKeys <- either (throwIO . Raw.BadArgument) pure (mapM (rawInputValue found) sourceKeys)
      let count = limit + 1
      ds <- case source of
        ByAttribute a   -> Raw.highest (hRaw h) a rawCur count
        ByKeys a _      -> Raw.highestIn (hRaw h) a rawKeys rawCur count
      let (shown, more) = splitAt limit ds
      subjects <- requireBackIds h (nub (map T.dE shown))
      let schema = Raw.hSchema (hRaw h)
          refs   = nub (concat [ collectRefs schema (T.dA d) (T.dV d) | d <- shown ])
      backRefs <- reverseIds h refs
      let backs = M.union subjects backRefs
          entries = map (entry schema backs) shown
          next = if null more then Nothing
                 else indexCursor subjects <$> listToMaybe (reverse shown)
      pure (IndexPage entries next)
  where
    sourceKeys = case source of
      ByKeys _ keys -> keys
      _ -> []
    -- the cursor carries the value as it sits in the index (a 'VInt' for a reference target),
    -- so an unresolved target still anchors the next page; 'entryValue' is the converted one shown
    indexCursor subjects d = IndexCursor (publicValueOf (orderValue d)) (subjects M.! T.dE d)
    orderValue d = case source of
      ByAttribute _ -> T.dV d
      ByKeys _ _ -> case T.dV d of
        T.VTuple [_, Just order] -> order
        _                        -> T.dV d
    entry schema backs d = case source of
      ByAttribute _ -> IndexEntry (subjects' d) (convertValue schema (T.dA d) backs (T.dV d)) Nothing
      ByKeys a _ -> case T.dV d of
        T.VTuple [k, Just o] | [kp, op] <- tupleParts schema a ->
          IndexEntry (subjects' d) (convertValue schema op backs o) (convertValue schema kp backs <$> k)
        _ -> IndexEntry (subjects' d) (convertValue schema (T.dA d) backs (T.dV d)) Nothing
      where subjects' dd = backs M.! T.dE dd
    tupleParts schema a = maybe [] asTuple (M.lookup a schema)

-- | Chunk metadata public callers may need after a seal.  Numeric entity-id ranges are deliberately
-- omitted: they are internal addressing information, not public identity.
data ChunkSummary = ChunkSummary
  { csName    :: String
  , csTier    :: String
  , csKind    :: Kind
  , csMonth   :: Month
  , csEvents  :: Int
  , csIds     :: Int
  , csMinSeq  :: Word64
  , csMaxSeq  :: Word64
  , csHash    :: String
  } deriving (Eq, Show)

data SealReport = SealReport
  { srEvents     :: Int
  , srChunks     :: [ChunkSummary]
  , srGeneration :: Int
  } deriving (Eq, Show)

chunkSummary :: ChunkEntry -> ChunkSummary
chunkSummary c = ChunkSummary (ceName c) (ceTier c) (ceKind c) (ceMonth c) (ceEvents c) (ceIds c)
                              (ceMinSeq c) (ceMaxSeq c) (ceHash c)

seal :: Hosi -> IO (Maybe SealReport)
seal h = fmap (\r -> SealReport (Raw.srEvents r) (map chunkSummary (Raw.srChunks r)) (Raw.srGeneration r)) <$> Raw.seal (hRaw h)

rebuildKhana :: Hosi -> IO ()
rebuildKhana = Raw.rebuildKhana . hRaw

verify :: Hosi -> IO [String]
verify = Raw.verify . hRaw

stats :: Hosi -> IO Stats
stats = Raw.stats . hRaw

backup :: Hosi -> FilePath -> IO BackupDone
backup h = Raw.backup (hRaw h)

clean :: Hosi -> CleanOptions -> IO CleanReport
clean h = Raw.clean (hRaw h)

freeze :: Hosi -> FreezeOptions -> IO FreezeReport
freeze h = Raw.freeze (hRaw h)

-- | 'Hosigraph.Internal.Raw.carry': in each closed month, keep only the events that make "now" at the cut.
carry :: Hosi -> CarryOptions -> IO CarryReport
carry h = Raw.carry (hRaw h)

-- | A query input.  Entity references inside values are explicit 'VRef's; use 'InRulesEdn' for
-- rule text so tagged public entity literals can be rewritten.
data Input
  = InScalar Value
  | InColl [Value]
  | InRel [[Value]]
  | InRulesEdn Tx.Text
  deriving (Eq, Show)

-- | How to read one query result column.  'RAttr' uses the schema, including tuple parts; 'REntity'
-- treats the column as an entity id.  Bare longs in 'RRaw' columns remain ordinary longs.
data ResultColumn
  = RRaw
  | REntity
  | RAttr Keyword
  | RPull
  deriving (Eq, Show)

-- | A pulled tree with public values.  Its shape follows Datalevin's pull result, but every
-- reference is explicit and no numeric entity id is exposed.
data Pulled
  = PScalar Value
  | PMany [Pulled]
  | PEntity [(Keyword, Pulled)]
  deriving (Eq, Show)

data Cell = CVal Value | CPull Pulled deriving (Eq, Show)

inputRefs :: Input -> [Id]
inputRefs x = case x of
  InScalar v -> refsInValue v
  InColl vs -> concatMap refsInValue vs
  InRel rows -> concatMap (concatMap refsInValue) rows
  InRulesEdn _ -> []

rawInput :: M.Map Id Raw.HosiId -> Input -> Either String Q.Input
rawInput resolved x = case x of
  InScalar v -> Q.InScalar <$> rawInputValue resolved v
  InColl vs -> Q.InColl <$> mapM (rawInputValue resolved) vs
  InRel rows -> Q.InRel <$> mapM (mapM (rawInputValue resolved)) rows
  InRulesEdn t -> Right (Q.InRulesEdn t)

taggedRefs :: Edn -> [T.Value]
taggedRefs e = case e of
  EVec [EKw "hosi/ref", x] -> either (const []) pure (ednToValue x)
  EVec xs -> concatMap taggedRefs xs
  EList xs -> concatMap taggedRefs xs
  EMap xs -> concatMap (\(a,b) -> taggedRefs a ++ taggedRefs b) xs
  ESet xs -> concatMap taggedRefs xs
  _ -> []

rewriteTagged :: M.Map T.Value Raw.HosiId -> Edn -> Edn
rewriteTagged resolved e = case e of
  EVec [EKw "hosi/ref", x]
    | Right v <- ednToValue x
    , Just n <- M.lookup v resolved -> EInt (fromIntegral n)
  EVec xs -> EVec (map (rewriteTagged resolved) xs)
  EList xs -> EList (map (rewriteTagged resolved) xs)
  EMap xs -> EMap [ (rewriteTagged resolved a, rewriteTagged resolved b) | (a,b) <- xs ]
  ESet xs -> ESet (map (rewriteTagged resolved) xs)
  _ -> e

rewriteEntityLiteralsWith :: ForwardResolver -> Tx.Text -> IO Tx.Text
rewriteEntityLiteralsWith resolve txt = case readEdn txt of
  Left err -> throwIO (Raw.BadArgument ("query: " ++ err))
  Right edn -> do
    let vals = nub (taggedRefs edn)
    found <- resolve vals
    case [ v | (v, mn) <- zip vals found, mn == Nothing ] of
      [] -> do
        let resolved = M.fromList [ (v, n) | (v, Just n) <- zip vals found ]
        pure (renderEdn (rewriteTagged resolved edn))
      _ -> throwIO (Raw.BadArgument "query: a tagged entity literal names no entity")

prepareQueryWith :: ForwardResolver -> Tx.Text -> [Input] -> IO (Tx.Text, [Q.Input])
prepareQueryWith resolve txt inputs = do
  txt' <- rewriteEntityLiteralsWith resolve txt
  let refs = concatMap inputRefs inputs
  found <- requireIdsWith resolve refs
  raws <- mapM (\input -> case input of
    InRulesEdn rules -> Q.InRulesEdn <$> rewriteEntityLiteralsWith resolve rules
    _ -> either (throwIO . Raw.BadArgument) pure (rawInput found input)) inputs
  pure (txt', raws)

prepareQuery :: Hosi -> Tx.Text -> [Input] -> IO (Tx.Text, [Q.Input])
prepareQuery h = prepareQueryWith (Raw.lookupPrimaryIds (hRaw h))

pullOutputKey :: Q.PullAttr -> Keyword
pullOutputKey pa = maybe (Q.paName pa) Keyword (Q.paAs pa)

pullAttrFor :: Q.Pattern -> Keyword -> Maybe Q.PullAttr
pullAttrFor pat key = case [ pa | Q.PAttr pa <- pat, pullOutputKey pa == key ] of
  pa:_ -> Just pa
  []   -> Nothing

hasWild :: Q.Pattern -> Bool
hasWild = any (\x -> case x of Q.PWild -> True; _ -> False)

isEntityScalar :: Schema -> Q.PullAttr -> T.Value -> Bool
isEntityScalar schema pa v = case v of
  T.VInt _ -> kwText (Q.paKey pa) == "db/id" || Q.paReverse pa || (asType <$> M.lookup (Q.paKey pa) schema) == Just TRef
  _ -> False

entityScalarRefs :: T.Value -> [Raw.HosiId]
entityScalarRefs v = case v of T.VInt n -> [n]; _ -> []

collectPulledAt :: Schema -> Q.Pattern -> Q.PullAttr -> Q.Pulled -> [Raw.HosiId]
collectPulledAt schema parent pa p = case p of
  Q.PScalar v
    | isEntityScalar schema pa v -> entityScalarRefs v
    | otherwise -> collectRefs schema (Q.paKey pa) v
  Q.PMany xs -> concatMap (collectPulledAt schema parent pa) xs
  Q.PEntity pairs -> collectPulledEntity schema subpat (Q.PEntity pairs)
  where
    subpat = case Q.paSub pa of
      Just sp -> sp
      Nothing -> case Q.paRecur pa of
        Q.RNone -> []
        _ -> parent

collectPulledEntity :: Schema -> Q.Pattern -> Q.Pulled -> [Raw.HosiId]
collectPulledEntity schema pat p = case p of
  Q.PEntity pairs -> concat
    [ case pullAttrFor pat key of
        Just pa -> collectPulledAt schema pat pa child
        Nothing
          | hasWild pat -> collectPulledAt schema pat (Q.plain key) child
          | otherwise -> collectPulledAt schema pat (Q.plain key) child
    | (key, child) <- pairs ]
  Q.PMany xs -> concatMap (collectPulledEntity schema pat) xs
  Q.PScalar v -> case v of T.VInt n -> [n]; _ -> []

collectCellRefs :: Schema -> [ResultColumn] -> [Maybe Q.Pattern] -> [Q.Cell] -> [Raw.HosiId]
collectCellRefs schema cols pats cells = concat
  [ case (cell, col, mpat) of
      (Q.CVal v, REntity, _) -> case v of T.VInt n -> [n]; _ -> []
      (Q.CVal v, RAttr a, _) -> collectRefs schema a v
      (Q.CPull p, RPull, Just pat) -> collectPulledEntity schema pat p
      _ -> []
  | (cell, col, mpat) <- zip3 cells (cols ++ repeat RRaw) (pats ++ repeat Nothing)
  ]

convertPulledAt :: Schema -> M.Map Raw.HosiId Id -> Q.Pattern -> Q.PullAttr -> Q.Pulled -> Pulled
convertPulledAt schema backs parent pa p = case p of
  Q.PScalar v
    | isEntityScalar schema pa v -> case v of
        T.VInt n -> PScalar (VRef (maybe Unresolved Resolved (M.lookup n backs)))
        _ -> PScalar (publicValueOf v)
    | otherwise -> PScalar (convertValue schema (Q.paKey pa) backs v)
  Q.PMany xs -> PMany (map (convertPulledAt schema backs parent pa) xs)
  Q.PEntity _ -> convertPulledEntity schema backs subpat p
  where
    subpat = case Q.paSub pa of
      Just sp -> sp
      Nothing -> case Q.paRecur pa of
        Q.RNone -> []
        _ -> parent

convertPulledEntity :: Schema -> M.Map Raw.HosiId Id -> Q.Pattern -> Q.Pulled -> Pulled
convertPulledEntity schema backs pat p = case p of
  Q.PEntity pairs -> PEntity
    [ (key, case pullAttrFor pat key of
              Just pa -> convertPulledAt schema backs pat pa child
              Nothing -> convertPulledAt schema backs pat (Q.plain key) child)
    | (key, child) <- pairs ]
  Q.PMany xs -> PMany (map (convertPulledEntity schema backs pat) xs)
  Q.PScalar v -> case v of
    T.VInt n -> PScalar (VRef (maybe Unresolved Resolved (M.lookup n backs)))
    _ -> PScalar (publicValueOf v)

pullPatterns :: Tx.Text -> [Maybe Q.Pattern]
pullPatterns txt = case readEdn txt >>= Q.parseQuery of
  Right q -> map (\fe -> case fe of Q.FPull _ pat -> Just pat; _ -> Nothing) (Q.qFind q)
  Left _ -> []

convertCellsWith :: Schema -> ReverseResolver -> [ResultColumn] -> [Maybe Q.Pattern] -> [[Q.Cell]] -> IO [[Cell]]
convertCellsWith schema reverse specs pats rows = do
  let width = maximum (0 : map length rows)
      cols = take width (specs ++ repeat RRaw)
      ppats = take width (pats ++ repeat Nothing)
      refs = nub (concatMap (collectCellRefs schema cols ppats) rows)
  backs <- reverse refs
  let convVal v col = case col of
        REntity -> case v of
          T.VInt n -> VRef (maybe Unresolved Resolved (M.lookup n backs))
          _ -> publicValueOf v
        RAttr a -> convertValue schema a backs v
        RRaw -> publicValueOf v
        RPull -> publicValueOf v
      conv cell col mpat = case (cell, col, mpat) of
        (Q.CPull p, RPull, Just pat) -> pure (CPull (convertPulledEntity schema backs pat p))
        (Q.CPull _, RPull, Nothing) -> throwIO (Raw.BadArgument "queryCells: RPull column has no pull pattern")
        (Q.CPull _, _, _) -> throwIO (Raw.BadArgument "queryCells: a pull result column must be declared RPull")
        (Q.CVal _, RPull, _) -> throwIO (Raw.BadArgument "queryCells: RPull was declared for a plain value column")
        (Q.CVal v, _, _) -> pure (CVal (convVal v col))
  mapM (\row -> mapM (\(cell, col, mpat) -> conv cell col mpat)
                  (zip3 row (cols ++ repeat RRaw) (ppats ++ repeat Nothing))) rows

convertCells :: Hosi -> [ResultColumn] -> [Maybe Q.Pattern] -> [[Q.Cell]] -> IO [[Cell]]
convertCells h = convertCellsWith (Raw.hSchema (hRaw h)) (reverseIds h)

resultRefs :: Schema -> [[T.Value]] -> [[ResultColumn]] -> [Raw.HosiId]
resultRefs schema rows specs = nub
  [ n
  | (row, cols) <- zip rows specs
  , (v, col) <- zip row cols
  , n <- case col of
      REntity -> case v of T.VInt n -> [n]; _ -> []
      RAttr a -> collectRefs schema a v
      RRaw -> []
      RPull -> []
  ]

convertRowsWith :: Schema -> ReverseResolver -> [ResultColumn] -> [[T.Value]] -> IO [[Value]]
convertRowsWith schema reverse specs rows = do
  let width = maximum (0 : map length rows)
      cols = take width (specs ++ repeat RRaw)
  backs <- reverse (resultRefs schema rows (map (const cols) rows))
  let conv v col = case col of
        REntity -> case v of
          T.VInt n -> VRef (maybe Unresolved Resolved (M.lookup n backs))
          _ -> publicValueOf v
        RAttr a -> convertValue schema a backs v
        RRaw -> publicValueOf v
        RPull -> publicValueOf v
  pure [ [ conv v col | (v, col) <- zip row (cols ++ repeat RRaw) ] | row <- rows ]

convertRows :: Hosi -> [ResultColumn] -> [[T.Value]] -> IO [[Value]]
convertRows h = convertRowsWith (Raw.hSchema (hRaw h)) (reverseIds h)

-- | Query with public ids.  Entity literals in query text use @[:hosi/ref id]@; inputs use 'Input';
-- result conversion is explicit through 'ResultColumn'.  Bare longs never become entity references.
query :: Hosi -> Tx.Text -> [Input] -> [ResultColumn] -> IO [[Value]]
query h txt inputs cols = do
  (txt', raws) <- prepareQuery h txt inputs
  rows <- Raw.query (hRaw h) txt' raws
  convertRows h cols rows

-- | Many public queries against one snapshot.  Each item is query text, inputs, and result columns.
queryMany :: Hosi -> [(Tx.Text, [Input], [ResultColumn])] -> IO [[[Value]]]
queryMany h qs = do
  prepared <- mapM (\(txt, inputs, _) -> prepareQuery h txt inputs) qs
  allRows <- Raw.queryMany (hRaw h) prepared
  mapM (\((_, _, cols), rows) -> convertRows h cols rows) (zip qs allRows)

-- | Like 'query', with pull expressions allowed in @:find@.  Declare pull columns as 'RPull' so
-- reference conversion can follow the pull pattern, including nested, reverse, limited and renamed attrs.
queryCells :: Hosi -> Tx.Text -> [Input] -> [ResultColumn] -> IO [[Cell]]
queryCells h txt inputs cols = do
  (txt', raws) <- prepareQuery h txt inputs
  rows <- Raw.queryCells (hRaw h) txt' raws
  convertCells h cols (pullPatterns txt') rows

-- | Many public cell queries against one snapshot.  Each item is query text, inputs, and result columns.
queryCellsMany :: Hosi -> [(Tx.Text, [Input], [ResultColumn])] -> IO [[[Cell]]]
queryCellsMany h qs = do
  prepared <- mapM (\(txt, inputs, _) -> prepareQuery h txt inputs) qs
  allRows <- Raw.queryCellsMany (hRaw h) prepared
  mapM (\((_, _, cols), (txt', _), rows) -> convertCells h cols (pullPatterns txt') rows)
       (zip3 qs prepared allRows)

-- | A backfilled khana with public-id conversion.  It is a partial or complete snapshot depending on
-- its 'Coverage'; references outside the snapshot are 'Unresolved' even when the live world can name them.
-- Resolution is deliberately snapshot-local: an input that names an entity outside the coverage is
-- unknown here, rather than silently depending on the live khana while the events lock is held.
data Snapshot = Snapshot
  { snapKhana   :: K.Khana
  , snapSchema  :: Schema
  , snapPk      :: PrimaryKey
  , snapResolve :: ForwardResolver
  , snapBack    :: IORef (Lru Raw.HosiId Id)
  }

snapshotResolveValues :: K.Khana -> PrimaryKey -> IORef (Lru T.Value Raw.HosiId) -> ForwardResolver
snapshotResolveValues khana pk cache vs0 = do
  let vs = nub vs0
  cached <- atomicModifyIORef' cache (lookupLru vs)
  let missing = [ v | v <- vs, v `M.notMember` cached ]
  found <- if null missing then pure M.empty else K.khanaLookupValues khana (Raw.pkAttr pk) missing
  unless (M.null found) $ atomicModifyIORef' cache (\old -> (insertLru (M.toList found) old, ()))
  let allFound = M.union found cached
  pure [ M.lookup v allFound | v <- vs ]

snapshotReverse :: Snapshot -> ReverseResolver
snapshotReverse snap = reverseIdsCached (snapBack snap) (snapPk snap) (K.khanaEntities (snapKhana snap))

snapshotConvertEntity :: Snapshot -> M.Map Keyword [T.Value] -> IO (M.Map Keyword [Value])
snapshotConvertEntity snap = convertEntityWith (snapSchema snap) (snapshotReverse snap)

closeSnapshot :: Snapshot -> IO ()
closeSnapshot = K.closeKhana . snapKhana

-- | Read one entity from a backfill snapshot.  A public id that names no entity there gives an empty entity.
snapshotGetEntity :: Snapshot -> Id -> IO (M.Map Keyword [Value])
snapshotGetEntity snap i = do
  found <- resolveIdsWith (snapResolve snap) [i]
  case M.lookup i found of
    Nothing -> pure M.empty
    Just n -> K.khanaEntity (snapKhana snap) n >>= snapshotConvertEntity snap

snapshotGetEntities :: Snapshot -> [Id] -> IO [M.Map Keyword [Value]]
snapshotGetEntities snap ids = do
  resolved <- resolveIdsWith (snapResolve snap) ids
  let present = [ i | i <- ids, i `M.member` resolved ]
      ns = map (resolved M.!) present
  raws <- K.khanaEntities (snapKhana snap) ns
  converted <- mapM (snapshotConvertEntity snap) raws
  let byId = M.fromList (zip present converted)
  pure [ fromMaybe M.empty (M.lookup i byId) | i <- ids ]

-- | Whether the public id currently has facts in this snapshot.  During partial backfill this can be
-- false even though the entity exists in the live world.
snapshotEntityExists :: Snapshot -> [Id] -> IO [Bool]
snapshotEntityExists snap ids = do
  entities <- snapshotGetEntities snap ids
  pure (map (not . M.null) entities)

snapshotQuery :: Snapshot -> Tx.Text -> [Input] -> [ResultColumn] -> IO [[Value]]
snapshotQuery snap txt inputs cols = do
  (txt', raws) <- prepareQueryWith (snapResolve snap) txt inputs
  rows <- K.khanaQuery (snapKhana snap) txt' raws
  convertRowsWith (snapSchema snap) (snapshotReverse snap) cols rows

snapshotQueryMany :: Snapshot -> [(Tx.Text, [Input], [ResultColumn])] -> IO [[[Value]]]
snapshotQueryMany snap qs = do
  prepared <- mapM (\(txt, inputs, _) -> prepareQueryWith (snapResolve snap) txt inputs) qs
  allRows <- K.khanaQueryMany (snapKhana snap) prepared
  mapM (\((_, _, cols), rows) -> convertRowsWith (snapSchema snap) (snapshotReverse snap) cols rows) (zip qs allRows)

snapshotQueryCells :: Snapshot -> Tx.Text -> [Input] -> [ResultColumn] -> IO [[Cell]]
snapshotQueryCells snap txt inputs cols = do
  (txt', raws) <- prepareQueryWith (snapResolve snap) txt inputs
  rows <- K.khanaQueryCells (snapKhana snap) txt' raws
  convertCellsWith (snapSchema snap) (snapshotReverse snap) cols (pullPatterns txt') rows

snapshotQueryCellsMany :: Snapshot -> [(Tx.Text, [Input], [ResultColumn])] -> IO [[[Cell]]]
snapshotQueryCellsMany snap qs = do
  prepared <- mapM (\(txt, inputs, _) -> prepareQueryWith (snapResolve snap) txt inputs) qs
  allRows <- K.khanaQueryCellsMany (snapKhana snap) prepared
  mapM (\((_, _, cols), (txt', _), rows) -> convertCellsWith (snapSchema snap) (snapshotReverse snap) cols (pullPatterns txt') rows)
       (zip3 qs prepared allRows)

-- | Count live entities missing the configured primary id.  This is the supported pre-0.3
-- migration check; no numeric entity id is exposed.
migrationStatus :: Hosi -> IO Mig.MigrationStatus
migrationStatus = Mig.migrationStatus . hRaw

-- | Assign host-generated public ids to every live entity that lacks one.  The generator runs once
-- per missing entity; normal primary-key uniqueness rules reject duplicates.
migrateMissingPrimaryIds :: Hosi -> IO Id -> IO Mig.MigrationStatus
migrateMissingPrimaryIds h generate =
  Mig.migrateMissingPrimaryIds (hRaw h) (idValue <$> generate)


-- | Assign caller-provided public ids to live entities that lack one.  Fewer ids than missing
-- entities migrate a deterministic prefix and may be repeated; more are refused.
migrateMissingPrimaryIdsProvided :: Hosi -> [Id] -> IO Mig.MigrationStatus
migrateMissingPrimaryIdsProvided h ids =
  Mig.migrateMissingPrimaryIdsProvided (hRaw h) (map idValue ids)

-- | Compatibility migration for pre-0.3 applications that exposed numeric hosigraph ids: preserve
-- those numbers as decimal string public ids, without exposing them through this API.
migrateMissingPrimaryIdsAsNumericStrings :: Hosi -> IO Mig.MigrationStatus
migrateMissingPrimaryIdsAsNumericStrings = Mig.migrateMissingPrimaryIdsAsNumericStrings . hRaw

-- | Read events newest-first into an independently queryable snapshot.  The callback receives the same
-- public snapshot wrapper at every stage; the returned snapshot must be closed with 'closeSnapshot'.
backfillSince :: Hosi -> FilePath -> Month -> (BackfillStage -> Snapshot -> IO ()) -> IO (Snapshot, Coverage)
backfillSince h dir since each = do
  let schema = Raw.hSchema (hRaw h)
      pk = primaryKey h
      limit = hcPrimaryIdCacheEntries (Raw.hCfg (hRaw h))
  backs <- newIORef (emptyLru limit)
  forwards <- newIORef (emptyLru limit)
  let make k = Snapshot k schema pk (snapshotResolveValues k pk forwards) backs
  (k, cov) <- Raw.backfillSince (hRaw h) dir since (\stage khana -> each stage (make khana))
  pure (make k, cov)

-- | A live backfill ('Raw.startLiveBackfill'), with its khana as a public 'Snapshot'.  The snapshot is read while the
-- backfill goes on, and the writes are folded into it as they commit; it is closed when the backfill is swapped in or let go of.
data LiveBackfill = LiveBackfill
  { liveRaw      :: Raw.LiveBackfill
  , liveSnapshot :: Snapshot   -- ^ the backfill's khana as it is now: do not close it ('abandonLiveBackfill' does)
  }

-- | Start reading the entities created in @since@ or after, newest first, into a khana beside the world's
-- ('Raw.liveBackfillDir').  Nothing is read until the first 'liveBackfillStep'; writes go on as usual, and each one that
-- commits is folded into the backfill too.  While it is under way, 'erase', 'clean' and 'freeze' are refused.
startLiveBackfill :: Hosi -> Month -> IO LiveBackfill
startLiveBackfill h since = do
  let schema = Raw.hSchema (hRaw h)
      pk = primaryKey h
      limit = hcPrimaryIdCacheEntries (Raw.hCfg (hRaw h))
  -- everything that could fail is done before the backfill starts: after it, only the handle is made
  backs <- newIORef (emptyLru limit)
  forwards <- newIORef (emptyLru limit)
  lb <- Raw.startLiveBackfill (hRaw h) since
  let k = Raw.liveBackfillKhana lb
  pure (LiveBackfill lb (Snapshot k schema pk (snapshotResolveValues k pk forwards) backs))

-- | Read one more step (the log first, then the sealed groups from the newest to the oldest), holding the events lock for
-- that step only.  'Nothing' when there is nothing left to read.
liveBackfillStep :: LiveBackfill -> IO (Maybe BackfillStage)
liveBackfillStep = Raw.liveBackfillStep . liveRaw

liveBackfillCoverage :: LiveBackfill -> IO Coverage
liveBackfillCoverage = Raw.liveBackfillCoverage . liveRaw

-- | Every step is read and nothing was left out (it was started from the oldest month of the world): it can be swapped in.
liveBackfillWhole :: LiveBackfill -> IO Bool
liveBackfillWhole = Raw.liveBackfillWhole . liveRaw

-- | Make a whole live backfill the world's khana.  'BadArgument' when it is not whole.
swapInBackfill :: LiveBackfill -> IO ()
swapInBackfill = Raw.swapInBackfill . liveRaw

-- | Stop a live backfill and remove its khana; the world is not touched.
abandonLiveBackfill :: LiveBackfill -> IO ()
abandonLiveBackfill = Raw.abandonLiveBackfill . liveRaw

-- | Let go of whatever live backfill this 'Hosi' has under way, without its handle (a 'startLiveBackfill' that was cancelled
-- after the backfill had started, say).  Nothing under way: nothing happens.
abandonLiveBackfillOf :: Hosi -> IO ()
abandonLiveBackfillOf = Raw.abandonLiveBackfillOf . hRaw

-- | What to erase, named publicly.  'EraseRange' is a creation-order span whose endpoints are
-- public ids; the numeric range stays inside Raw.
data Erasure
  = EraseIds [Id]
  | EraseRange Id Id
  | EraseBetween UTCTime UTCTime
  | EraseOwnedBy [Keyword] [Id] (Maybe (UTCTime, UTCTime))
  | EraseOwnedThrough [[Keyword]] [Id] -- ^ Scan each ownership level before erasing any of them.
  deriving (Eq, Show)

data EraseReport = EraseReport
  { erGeneration :: Int
  , erDropped    :: [String]
  , erRecorded   :: [String]
  , erRetracted  :: Integer
  , erOwned      :: [Id]
  } deriving Show

requireBackIds :: Hosi -> [Raw.HosiId] -> IO (M.Map Raw.HosiId Id)
requireBackIds h ns = do
  backs <- reverseIds h ns
  case [ n | n <- ns, n `M.notMember` backs ] of
    [] -> pure backs
    _:_ -> throwIO (Raw.BadArgument ("an entity has no public primary id; finish migration through Hosigraph.Internal.Raw first"))


-- Erase scans may meet ids that were erased before.  Those have no live facts and can be ignored;
-- a live entity without a public primary id is still an unfinished migration.
requireEraseBackIds :: Hosi -> [Raw.HosiId] -> IO (M.Map Raw.HosiId Id)
requireEraseBackIds h ns = do
  backs <- reverseIds h ns
  let missing = [ n | n <- ns, n `M.notMember` backs ]
  if null missing
    then pure backs
    else do
      entities <- Raw.getEntities (hRaw h) missing
      let unmigrated = [ n | (n, entity) <- zip missing entities, not (M.null entity) ]
      case unmigrated of
        [] -> pure backs
        _  -> throwIO (Raw.BadArgument ("an entity has no public primary id; finish migration through Hosigraph.Internal.Raw first"))

resolveEraseIds :: Hosi -> [Id] -> IO [Raw.HosiId]
resolveEraseIds h ids = M.elems . M.filterWithKey (\i _ -> i `elem` ids) <$> resolveIds h ids

rawErasure :: Hosi -> Erasure -> IO Raw.Erasure
rawErasure h e = case e of
  EraseIds ids -> Raw.EraseIds <$> resolveEraseIds h ids
  EraseRange lo hi -> do
    found <- requireIds h [lo, hi]
    pure (Raw.EraseRange (found M.! lo) (found M.! hi))
  EraseBetween from to -> pure (Raw.EraseBetween from to)
  EraseOwnedBy attrs owners window -> do
    found <- resolveIds h owners
    pure (Raw.EraseOwnedBy attrs (map (found M.!) (filter (`M.member` found) owners)) window)
  EraseOwnedThrough levels owners -> Raw.EraseOwnedThrough levels <$> resolveEraseIds h owners

-- | Erase entities named by public ids.  Owned ids are reverse-resolved before the erase commits,
-- because their public names cannot be recovered from the khana afterwards.  The reverse cache is
-- cleared afterwards, just as Raw clears the forward cache.
erase :: Hosi -> [Erasure] -> IO EraseReport
erase h es = do
  raw <- mapM (rawErasure h) es
  audit <- newIORef M.empty
  rr <- Raw.eraseWithAudit (hRaw h) raw (\ids -> requireEraseBackIds h ids >>= writeIORef audit)
  owned <- readIORef audit
  atomicModifyIORef' (hIdsBack h) (\old -> (clearLru old, ()))
  pure (EraseReport (Raw.erGeneration rr) (Raw.erDropped rr) (Raw.erRecorded rr) (Raw.erRetracted rr)
                    [ pid | n <- Raw.erOwned rr, Just pid <- [M.lookup n owned] ])

-- | Read entities named by values of a unique attribute.  Reference-valued lookup inputs use
-- explicit 'VRef'; bare longs are ordinary longs.
getEntitiesBy :: Hosi -> Keyword -> [Value] -> IO [Maybe (M.Map Keyword [Value])]
getEntitiesBy h a vs = do
  let refs = concatMap refsInValue vs
  found <- requireIds h refs
  raws <- either (throwIO . Raw.BadArgument) pure (mapM (rawInputValue found) vs)
  entities <- Raw.getEntitiesBy (hRaw h) a raws
  mapM (traverse (convertEntity h)) entities

entityExists :: Hosi -> [Id] -> IO [Bool]
entityExists h ids = do
  found <- resolveIds h ids
  pure [ i `M.member` found | i <- ids ]

getEntity :: Hosi -> Id -> IO (M.Map Keyword [Value])
getEntity h i = do
  found <- resolveIds h [i]
  case M.lookup i found of
    Nothing -> pure M.empty
    Just n -> Raw.getEntity (hRaw h) n >>= convertEntity h

getEntities :: Hosi -> [Id] -> IO [M.Map Keyword [Value]]
getEntities h ids = do
  resolved <- resolveIds h ids
  let present = [ i | i <- ids, i `M.member` resolved ]
      ns = map (resolved M.!) present
  raws <- Raw.getEntities (hRaw h) ns
  converted <- mapM (convertEntity h) raws
  let byId = M.fromList (zip present converted)
  pure [ fromMaybe M.empty (M.lookup i byId) | i <- ids ]

data Event = Event
  { evSeq  :: !Word64
  , evKind :: !Kind
  , evId   :: !Id
  , evAttr :: !Keyword
  , evVal  :: !Value
  } deriving Show

history :: Hosi -> Id -> IO [Event]
history h i = do
  found <- resolveIds h [i]
  case M.lookup i found of
    Nothing -> pure []
    Just n  -> Raw.history (hRaw h) n >>= convertEvents h

-- | 'history' plus the physical lookup trace.  The trace contains counts and paths, not numeric ids.
historyTrace :: Hosi -> Id -> IO ([Event], Raw.LookupTrace)
historyTrace h i = do
  found <- requireIds h [i]
  (evs, trace) <- Raw.historyTrace (hRaw h) (found M.! i)
  events <- convertEvents h evs
  pure (events, trace)

convertEvents :: Hosi -> [Raw.Event] -> IO [Event]
convertEvents h evs = do
  let schema = Raw.hSchema (hRaw h)
      refs = nub [ n | e <- evs, Just TRef <- [asType <$> M.lookup (Raw.evAttr e) schema], T.VInt n <- [Raw.evVal e] ]
      subjects = map Raw.evId evs
  backs <- reverseIds h (nub (subjects ++ refs))
  pure [ publicEvent schema backs e | e <- evs ]

publicEvent :: Schema -> M.Map Raw.HosiId Id -> Raw.Event -> Event
publicEvent schema backs e = Event (Raw.evSeq e) (Raw.evKind e) subject (Raw.evAttr e) val
  where
    subject = fromMaybe (error "unmigrated entity in public history") (M.lookup (Raw.evId e) backs)
    val = case (asType <$> M.lookup (Raw.evAttr e) schema, Raw.evVal e) of
      (Just TRef, T.VInt n) -> VRef (maybe Unresolved Resolved (M.lookup n backs))
      (_, v) -> publicValueOf v

listToMaybe :: [a] -> Maybe a
listToMaybe [] = Nothing
listToMaybe (x:_) = Just x
