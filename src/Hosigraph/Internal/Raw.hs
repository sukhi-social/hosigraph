{-# LANGUAGE CPP #-}
-- SPDX-License-Identifier: BlueOak-1.0.0
{-# LANGUAGE OverloadedStrings, ScopedTypeVariables #-}
-- |
-- Module      : Hosigraph
-- Description : hosigraph: an embedded database that keeps the past as events (tail, chunks, manifest) and "now" as a khana (Datalevin).
--
-- > import Hosigraph
-- >
-- > main = withHosi "/tmp/hosi" schema $ \h -> do
-- >   r <- write h [ Create (Tmp 1) "person/name" (Lit (VStr "Frege"))
-- >                , Create (Tmp 1) "person/age"  (Lit (VInt 70)) ]
-- >   let frege = wrTemps r M.! 1
-- >   getEntity h frege >>= print          -- "now", from the khana
-- >   _ <- seal h                          -- freeze the tail into hot chunks
-- >   history h frege >>= mapM_ print      -- every event about it, via the MPHF
--
-- A 'Hosi' (星) holds two parts, and read together they say 「ほしかな」, 「星かな？」:
--
-- * "Hosigraph.Internal.Events": the events, which are the truth (tail, chunks, manifest);
-- * "Hosigraph.Internal.Khana": 刹那 (setsuna), the instant "now" they add up to, kept in a Datalevin
--   database.  It is derived: it can be thrown away and folded again at any time.
--
-- > write ──► events/tail.log ──seal──► events/chunks/<name>/{chunk.hosi, mphf.idx, filter.bin}
-- >                 │                              │          (events/manifest lists the chunks)
-- >                 └──────────── fold ────────────┴───────► khana/  ("now", Datalog)
--
-- == What 0.1 promises (and 0.2 keeps)
--
-- hosigraph is for /one process on one machine, on a local disk/ (a world has one opener: a second one is refused,
-- 'WorldBusy', even if it only wants to read; a shared lock for readers is not in 0.2), and it brings Datalevin along
-- (the @dtlv@ program, or a JVM and the standalone jar).  0.2 asks more of the khana (tuples, words, an order) and nothing
-- more of the files.
--
-- * /What it wrote, it reads./  A world that 0.1.0 wrote is read by every 0.1.x and 0.2.x (the files, not the khana: that is derived,
--   and is simply made again).  A test opens such a world, kept in the repository.  A format that this code does not know
--   is refused ('Corrupt') and not touched.
-- * /Stable/ are the names under the headings of the export list /before/ "Experimental".  Within 0.2.x they are not
--   removed, and what they mean does not change.  New names, new fields of 'HosiConfig' and the reports, and new constructors
--   of 'HosiError' may come (build a config with @defaultConfig { .. }@; keep a catch-all case when you match an error).
-- * /Experimental/ (the last headings) may change, or go, in a 0.2.x; the changelog says so when it happens.
--   They are the ones whose meaning is not settled yet: cold storage ('freeze'), how a question was answered ('historyTrace'),
--   the numbers ('stats'), reading the past into a khana ('backfillSince'), and the newest /n/ from the end of an index
--   ('highest', 'highestIn': an order that is not a long, and the other direction, may come).
-- * /Not promised/: any module other than this one, except the part of "Hosigraph.Internal.Events" that the guide lists
--   (use the events alone, without a khana).  The others are exposed so that the tests and tools can reach them.
-- * /Not in 0.2/: S3, sync, metrics, JSON-LD import, thaw and compression of cold chunks,
--   Windows, a network file system.
module Hosigraph.Internal.Raw
  ( -- * Opening
    Hosi(..), HosiConfig(..), PrimaryKey(..), defaultConfig, openHosi, openHosiWith, openHosiShared, closeHosi, withHosi
  , KhanaRuntime, newKhanaRuntime, closeKhanaRuntime
    -- * Where "now" lives
  , KhanaBackend(..), khanaRust, khanaIsRust, khanaDirName, RacketPaths(..), defaultReaders, racketPathsUnder, racketPathsIn, racketPathsHome, racketPathsBundle
    -- * Writing
  , Op(..), Ref(..), Val(..), WriteReport(..), write, writeMany
  , Cond(..), writeIf
  , SealReport(..), seal
    -- * Erasing (an id, a span of ids, a span of time)
  , Erasure(..), EraseReport(..), erase, eraseWithAudit
    -- * Letting erased things go from the disk
  , CleanOptions(..), defaultCleanOptions, CleanReport(..), clean
    -- * Reading "now" (the khana)
  , getEntity, query, queryCells
    -- * Public ids and lookup refs
  , lookupIds, lookupPrimaryIds, getEntitiesBy, getEntitiesByPrimaryId
    -- * Reading many at once (one snapshot; one round trip with Datalevin)
  , getEntities, queryMany, queryCellsMany
    -- * Reading the past (events: chunks + tail, point lookup by id)
  , history
    -- * Keeping it honest
  , rebuildKhana, verify
    -- * Ids
  , HosiId, describeId, idMonth, showMonth, Month, Clock, systemClock
    -- * Re-exported (the words of the khana)
  , Value(..), Keyword(..), Datom(..), Schema, Input(..), Cell(..), attr, ref, many, identity, uniqueValue, tuple, fulltext, ValueType(..)
  , Event(..), Kind(..), HosiError(..)
    -- * Experimental (may change, or go, in a 0.2.x)
    -- ** Cold storage: a quiet month goes cold
  , FreezeOptions(..), defaultFreezeOptions, FreezeReport(..), freeze
    -- ** The carry: a closed month keeps only what makes now
  , CarryOptions(..), defaultCarryOptions, CarryReport(..), carry
    -- ** How a question about the past was answered
  , historyTrace, LookupTrace(..), Probe(..), probeSays
    -- ** The newest n, from the end of an index
  , highest, highestIn
  , IndexSource(..), IndexCursor(..), IndexEntry(..), IndexPage(..), indexPage
    -- ** A copy of an open world
  , BackupDone(..), backup
    -- ** The numbers
  , Stats(..), stats
    -- ** Reading the past into a khana, newest first
  , Coverage(..), cvQueryable, BackfillStage(..), backfillSince
    -- ** Live backfill: read the past newest first while writes go on, and swap it in when it is whole
  , LiveBackfill, startLiveBackfill, liveBackfillStep, liveBackfillKhana, liveBackfillCoverage, liveBackfillWhole
  , swapInBackfill, abandonLiveBackfill, abandonLiveBackfillOf, liveBackfillDir, liveBackfillRoot
    -- ** Words made by a tokenizer of the host (Japanese search, say)
  , Tokenizer(..), newKhanaRuntimeWith
  ) where

import           Control.Exception
import           Control.Monad
import           Data.Char (isDigit)
import           Data.List (isInfixOf, isPrefixOf, nub, partition)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.IORef
import           Data.Maybe (catMaybes, isJust, isNothing, listToMaybe, mapMaybe)
import qualified Data.Text as T
import           Data.Time.Clock (UTCTime)
import           Text.Read (readMaybe)
import           Data.Unique (hashUnique, newUnique)
import           Data.Word
import           System.Directory
import           System.FilePath ((</>), addTrailingPathSeparator)

import           Hosigraph.Internal.Backfill
import qualified Hosigraph.Internal.Erase as Erase
import           Hosigraph.Internal.Event
import           Hosigraph.Internal.Fold (carryEvents)
import           Hosigraph.Internal.Events (Events, EventsConfig(..), EventsStats(..), LookupTrace(..), Recorded(..), SealReport(..), BackupDone(..))
import qualified Hosigraph.Internal.Events as E
import           Hosigraph.Internal.Id
import           Hosigraph.Internal.Khana
import           Hosigraph.Internal.Khana.Racket (RacketPaths(..), defaultReaders, racketPathsUnder, racketPathsIn, racketPathsHome, racketPathsBundle, racketAvailable, khanaIsRust)
import           Hosigraph.Internal.Manifest (ChunkEntry(..), Manifest(..))
import           Hosigraph.Lru
import           Hosigraph.Internal.Probe
import           Hosigraph.Internal.Sync
import           Takka.Syntax (Input(..), Cell(..))
import           Takka.Types

-- ---------------------------------------------------------------------------
-- Configuration and state

-- | The host-owned primary key of an entity: a unique string or UUID attribute whose value the host
-- chooses (a ULID, a prefixed id, a UUIDv7, ...).  hosigraph keeps resolving it to the time-sortable
-- internal id that the events and the khana use, so that internal id does not have to be the id of the host.
data PrimaryKey = PrimaryKey
  { pkAttr :: Keyword     -- ^ the attribute that holds the public id
  , pkType :: ValueType   -- ^ 'TString' or 'TUuid'
  } deriving (Eq, Show)

data HosiConfig = HosiConfig
  { hcSealEvents  :: Int              -- ^ seal when the tail holds this many events (design: still open)
  , hcSealAgeMs   :: Maybe Integer    -- ^ ...or when its oldest event is this old (checked on each write)
  , hcBlockEvents :: Int              -- ^ target events per block inside a chunk
  , hcColdBlockEvents :: Int          -- ^ ...inside a cold chunk (bigger: it is scanned more than it is asked for one id)
  , hcColdAfterMs :: Maybe Integer    -- ^ 'freeze' puts a (kind × month) nobody has read or written for this long into a cold chunk; 'Nothing' (the default): none is cold, and the use of units is not kept
  , hcSync        :: Bool             -- ^ fsync the tail on every write (turn off only for experiments)
  , hcKhanaBackend :: KhanaBackend    -- ^ where "now" lives: Datalevin through a resident JVM (the default; give it the real jar), or through @dtlv@
  , hcClock       :: Clock            -- ^ milliseconds since the POSIX epoch (tests inject their own)
  , hcReaderCacheBytes :: Int         -- ^ memory the open chunk readers may hold together (least recently used go first)
  , hcTokenizer :: Maybe Tokenizer
    -- ^ /Experimental./ 'Nothing' (the default): the @fulltext@ attributes get the words of the JVM's analyzer (pairs of Han, kana
    --   and hangul characters), and only the JVM has them.  'Just': the words are made by this 'Tokenizer', in any backend (see the
    --   guide; @example/hosi-mikke@ makes one for Japanese from a morphological analyzer).  Used when this Hosi makes its own runtime,
    --   and then closing the Hosi closes it ('tkClose'); with 'openHosiShared' the runtime's own tokenizer ('newKhanaRuntimeWith') is
    --   the one.  A khana made with other words (another 'tkMark') is made again.
  , hcPrimaryKey :: Maybe PrimaryKey
    -- ^ 'Nothing' (the default): entities are named by hosigraph's internal time-sortable ids, as before.
    --   'Just': the attribute is made unique, every entity made through a @Tmp@ has to carry its host-chosen id in the same batch,
    --   and that id cannot be changed or deleted.  Existing entities may be given one once (for moving an old world).
  , hcLegacyReplay :: Bool -- ^ Recovery only: replay pre-rc.2 numeric and keyword coercions under the original schema.
  , hcPrimaryIdCacheEntries :: Maybe Int
    -- ^ Positive primary-id resolutions kept in memory.  The default is a bounded cache of 100,000 entries;
    --   'Nothing' means unbounded, and @Just 0@ turns the cache off.  When it is full, the entry used longest ago goes.  Correctness never depends on a hit; a miss is asked of the khana again.
  }

defaultConfig :: HosiConfig
defaultConfig = HosiConfig
  { hcSealEvents = 10000, hcSealAgeMs = Nothing, hcBlockEvents = 256, hcColdBlockEvents = 4096, hcColdAfterMs = Nothing
  , hcSync = True, hcKhanaBackend = KhanaDatalevinJvm "java" "datalevin-standalone.jar", hcClock = systemClock
  , hcReaderCacheBytes = 64 * 1024 * 1024, hcTokenizer = Nothing, hcPrimaryKey = Nothing
  , hcLegacyReplay = False, hcPrimaryIdCacheEntries = Just 100000 }

eventsConfig :: HosiConfig -> EventsConfig
eventsConfig c = EventsConfig
  { ecSealEvents = hcSealEvents c, ecSealAgeMs = hcSealAgeMs c, ecBlockEvents = hcBlockEvents c, ecColdBlockEvents = hcColdBlockEvents c, ecColdAfterMs = hcColdAfterMs c
  , ecSync = hcSync c, ecClock = hcClock c, ecReaderCacheBytes = hcReaderCacheBytes c }

data Hosi = Hosi
  { hDir    :: FilePath
  , hCfg    :: HosiConfig
  , hSchema :: Schema
  , hEvents :: Events                 -- ^ the truth
  , hKhana  :: IORef Khana            -- ^ the instant (swapped when it is rebuilt)
  , hRuntime :: KhanaRuntime          -- ^ what every khana of this Hosi shares (the resident JVM or repl, if any)
  , hOwnsRuntime :: Bool              -- ^ False when the runtime was lent ('openHosiShared'): closing this Hosi leaves it running
  , hNeedsRecovery :: IORef Bool     -- ^ a failed exchange may have committed facts that we rolled back in the log
  , hUncertainSeqs :: IORef (S.Set Word64) -- ^ seqs of batches kept after a lost reply: never acknowledged, so a rebuild may still cut them if the khana refuses them
  , hPrimaryIds :: IORef (Lru Value HosiId)    -- ^ positive public-id resolutions; primary ids cannot change, and 'erase' clears this
  , hLive :: IORef (Maybe LiveBackfill)        -- ^ the live backfill under way, if any: every committed write is folded into it too
  }

khanaDir :: Hosi -> FilePath
khanaDir h = hDir h </> khanaDirName (hcKhanaBackend (hCfg h))

-- | Where a new khana is built before it replaces the live one.
freshDir :: Hosi -> FilePath
freshDir h = khanaDir h ++ ".new"

backfillSuffix :: String
backfillSuffix = ".backfill"

-- | Where 'verify' builds the khana it compares against.
verifyDir :: Hosi -> FilePath
verifyDir h = hDir h </> ("verify-" ++ khanaDirName (hcKhanaBackend (hCfg h)))

-- | Fail early, and without touching any khana, if the chosen backend cannot start.
checkBackend :: KhanaBackend -> IO ()
checkBackend (KhanaDtlvRepl exe) = do
  found <- runnable exe
  unless found $ throwIO (BackendMissing ("KhanaDtlvRepl: no executable dtlv at " ++ show exe))
checkBackend (KhanaDatalevinJvm java jar) = do
  okJava <- runnable java
  unless okJava $ throwIO (BackendMissing ("KhanaDatalevinJvm: no java at " ++ show java))
  okJar <- doesFileExist jar
  unless okJar $ throwIO (BackendMissing ("KhanaDatalevinJvm: no Datalevin jar at " ++ show jar))
checkBackend (KhanaRacket paths) = do
  unless racketAvailable $ throwIO (BackendMissing "KhanaRacket: this hosigraph was built without the khana-racket flag (cabal build -f khana-racket)")
#ifdef KHANA_RUST
  pure ()   -- the Rust khana is linked in: the paths are of a Racket, and are not looked at
#else
  okDoor <- doesFileExist (rpEmbedRkt paths)
  unless okDoor $ throwIO (BackendMissing ("KhanaRacket: no khana-rkt door at " ++ show (rpEmbedRkt paths)))
  okBoot <- doesFileExist (rpBootDir paths </> "racket.boot")
  unless okBoot $ throwIO (BackendMissing ("KhanaRacket: no Racket boot files in " ++ show (rpBootDir paths)))
#endif

-- | The Rust khana inside this process (khana-rs), as a build with the flag @khana-rust@ (on by default) has it:
-- nothing else is started, and there is nothing to point it at.  In a build with @khana-racket@ instead, use
-- 'KhanaRacket' with the paths of that Racket.
khanaRust :: KhanaBackend
khanaRust = KhanaRacket (racketPathsUnder "")

-- | A path to an executable file, or a command name found on the PATH.
runnable :: FilePath -> IO Bool
runnable exe
  | '/' `elem` exe = do e <- doesFileExist exe
                        if e then executable <$> getPermissions exe else pure False
  | otherwise      = (/= Nothing) <$> findExecutable exe

-- | The caller's schema with the primary-key attribute enforced.  The attribute may already be
-- declared (then its type and cardinality have to agree); its uniqueness is strengthened when needed.
schemaWithPrimaryKey :: HosiConfig -> Schema -> Either String Schema
schemaWithPrimaryKey cfg schema0 = case hcPrimaryKey cfg of
  Nothing -> Right schema0
  Just pk
    | pkType pk `notElem` [TString, TUuid] ->
        Left ("primary key " ++ show (pkAttr pk) ++ " has to be a TString or a TUuid, not " ++ show (pkType pk))
    | otherwise -> case M.lookup (pkAttr pk) schema0 of
        Just s
          | asType s /= pkType pk ->
              Left ("primary key " ++ show (pkAttr pk) ++ " is declared as " ++ show (asType s) ++ ", not " ++ show (pkType pk))
          | asCard s /= One ->
              Left ("primary key " ++ show (pkAttr pk) ++ " has to have cardinality one")
          | not (null (asTuple s)) ->
              Left ("primary key " ++ show (pkAttr pk) ++ " cannot be a tuple")
          | asFulltext s ->
              Left ("primary key " ++ show (pkAttr pk) ++ " cannot be fulltext")
          | otherwise -> Right (M.insert (pkAttr pk) (unique s) schema0)
        Nothing -> Right (M.insert (pkAttr pk) (uniqueValue (attr (pkType pk))) schema0)
  where unique s = if asUnique s == NotUnique then s { asUnique = UniqueValue } else s

-- ---------------------------------------------------------------------------
-- Opening and recovery

openHosi :: FilePath -> Schema -> IO Hosi
openHosi = openHosiWith defaultConfig

-- | Open a database directory (creating it if new).
--
-- 1. the events recover themselves ("Hosigraph.Internal.Events": manifest, orphan chunks, torn tail);
-- 2. then the khana is made to agree with them: if it is missing, broken, or ahead of the
--    events, rebuild it; otherwise fold in whatever it has not seen yet.
openHosiWith :: HosiConfig -> FilePath -> Schema -> IO Hosi
openHosiWith cfg dir schema = openHosiWithRuntime Nothing cfg dir schema

-- | 'openHosiWith' on a runtime (the resident JVM, or the resident @dtlv repl@) that somebody else made with 'newKhanaRuntime' and keeps: this
-- Hosi uses it and 'closeHosi' does /not/ stop it, so many databases (a Hosi for each region, say) can live in one
-- JVM, which costs the memory and the start-up of one.  Whoever made the runtime closes it with 'closeKhanaRuntime',
-- after the last Hosi on it is closed.  A runtime is one pipe: the questions of all the Hosi on it to their khanas are
-- asked one at a time.
openHosiShared :: KhanaRuntime -> HosiConfig -> FilePath -> Schema -> IO Hosi
openHosiShared rt = openHosiWithRuntime (Just rt)

openHosiWithRuntime :: Maybe KhanaRuntime -> HosiConfig -> FilePath -> Schema -> IO Hosi
openHosiWithRuntime lent cfg dir schema0 = do
  schema <- either (throwIO . BadArgument) pure (schemaWithPrimaryKey cfg schema0)
  checkBackend (hcKhanaBackend cfg)
  createDirectoryDurable dir
  -- the world first: an opener that comes second is refused here ('WorldBusy'), before it starts a JVM or touches a khana
  ev <- E.openEvents (eventsConfig cfg) (dir </> "events")
  rt <- maybe (newKhanaRuntimeWith (hcKhanaBackend cfg) (hcTokenizer cfg)) pure lent `onException` E.closeEvents ev
  let owns = case lent of Nothing -> True; Just _ -> False
      letGo = if owns then closeKhanaRuntime rt else pure ()
  (do removePathForcibly (dir </> (khanaDirName (hcKhanaBackend cfg) ++ ".new"))
      removePathForcibly (dir </> (khanaDirName (hcKhanaBackend cfg) ++ backfillSuffix))
      ref0 <- newIORef (error "khana not opened yet")
      idCache <- newIORef (emptyLru (hcPrimaryIdCacheEntries cfg))
      recovery <- newIORef False
      uncertain <- newIORef S.empty
      live <- newIORef Nothing
      clearLiveRoot dir                                                                   -- a live backfill does not outlive its Hosi
      let h = Hosi dir cfg schema ev ref0 rt owns recovery uncertain idCache live
      lastS <- E.lastSeq ev
      conn <- recoverKhana h lastS
      writeIORef ref0 conn
      pure h) `onException` (letGo `finally` E.closeEvents ev)

closeHosi :: Hosi -> IO ()
closeHosi h =
  -- the khana and its runtime first, the events last: closing them lets go of the world, and nobody may open it on top of a khana that is still open
  -- (a live backfill goes first of all: it cannot be taken up again)
  (readIORef (hLive h) >>= mapM_ abandonLiveBackfill) `finally` (readIORef (hKhana h) >>= closeKhana) `finally` (if hOwnsRuntime h then closeKhanaRuntime (hRuntime h) else pure ()) `finally` E.closeEvents (hEvents h)

withHosi :: FilePath -> Schema -> (Hosi -> IO a) -> IO a
withHosi dir schema = bracket (openHosi dir schema) closeHosi

-- | Get a khana that agrees with the events.
--
-- A khana that is healthy, was folded under this very schema (it keeps a mark of it, see 'schemaMark') and is
-- only behind, catches up in place.  Every other khana is made again from the events, /beside/ the old one, and takes
-- its place only when it is whole (so a schema that cannot be applied leaves the old khana and the log as they were).
recoverKhana :: Hosi -> Word64 -> IO Khana
recoverKhana h lastS = do
  -- Look at the old khana first, with only its own bookkeeping declared (see 'peekKhana'): the schema may still be refused.
  r <- try (peekKhana (hRuntime h) (hcKhanaBackend (hCfg h)) (khanaDir h))
  case r of
    Left (_ :: SomeException) -> rebuildBeside False      -- it cannot be opened: which schema it was made under is not known
    Right (fs, gen, mark, kept) -> do
      mgen <- E.eraseGeneration ev
      let same = mark == Just (schemaMarkIn (hRuntime h) (hSchema h))
          unfit =
               fs > lastS || gen /= mgen    -- the khana saw a write the events never kept, or has not followed an erase (or is ahead of one)
            || fs == 0 && lastS > 0         -- it holds nothing, and there are events (it was lost)
      -- A schema that only adds attributes the log has no event of folds every event as before: that khana is kept.
      grown <- case addsOnly kept mark (hSchema h) of
        Just as | not unfit, fs > 0, not same -> do
          written <- E.withEventsLock ev (E.attrsWritten ev)
          pure (if any (`S.member` written) as then Nothing else Just as)
        _ -> pure Nothing
      let mustRebuild =
               unfit
            || fs > 0 && not same && isNothing grown   -- it was made under another schema, or from before the mark was kept
      let tupled a = maybe False (not . null . asTuple) (M.lookup a (hSchema h))
      if mustRebuild
        then rebuildBeside same
        else case grown of
          -- A new tuple is made from its parts, which the khana has.  khana-rs can; the others fold the events again.
          Just as | any tupled as -> if khanaIsRust then carryBeside as fs else rebuildBeside False
          _ -> do
            let openWith = openKhana (hRuntime h) (hcKhanaBackend (hCfg h)) (khanaDir h)
                stamp c = setSchemaMark c (hSchema h) >> syncKhana c
            -- A grown schema is stamped first, with the khana still opened under the old one: the backend keeps a schema
            -- as soon as it is opened with it.  Stopped in between, the old schema finds a mark that is not its own and
            -- makes the khana again (an earlier build does too), and the new one finds its mark.
            forM_ grown $ \as -> do
              before <- openWith (M.withoutKeys (hSchema h) (S.fromList as))
              stamp before `finally` closeKhana before
            conn <- openWith (hSchema h)
            -- only an empty khana with no events behind it gets here unmarked
            when (not same && isNothing grown) (stamp conn `onException` closeKhana conn)
            catchUp (forReplay (hcLegacyReplay (hCfg h)) conn) fs `onException` closeKhana conn
            pure conn
  where
    ev = hEvents h
    -- Copy the old khana, make the new tuples in the copy, and put a packed copy of that in the old one's place.  The
    -- old khana is only read, so being stopped anywhere leaves it as it was.  If any of it fails, the events are folded.
    carryBeside as fs = do
      let openAt dir = openKhana (hRuntime h) (hcKhanaBackend (hCfg h)) dir
          work = khanaDir h ++ backfillSuffix
          fresh = freshDir h
          clear = removePathForcibly work >> removePathForcibly fresh
      carried <- try $ flip finally (removePathForcibly work) $ do
        clear
        old <- openAt (khanaDir h) (M.withoutKeys (hSchema h) (S.fromList as))
        khanaCompactTo old work `finally` closeKhana old
        new <- openAt work (hSchema h)
        (do khanaBackfillTuples new
            setSchemaMark new (hSchema h)
            khanaCompactTo new fresh) `finally` closeKhana new
        placeFreshKhana h fresh
      case carried of
        Left (e :: SomeException)
          | Just (_ :: SomeAsyncException) <- fromException e -> throwIO e
          | otherwise -> rebuildBeside False
        Right () -> do
          conn <- openAt (khanaDir h) (hSchema h)
          catchUp (forReplay (hcLegacyReplay (hCfg h)) conn) fs `onException` closeKhana conn
          pure conn
    -- Fold a new khana from the events beside the old one, and put it in the old one's place when it is whole.
    -- @same@: the old khana says it was made under this very schema.  Then a logged batch the new khana refuses is one
    -- nobody was told was written (a crash between the log and the fold), and it is cut.  Otherwise the /schema/ may be what
    -- refuses it, and a batch that was acknowledged is not ours to cut: the open stops, and nothing is touched.
    rebuildBeside same = do
      let fresh = freshDir h
      removePathForcibly fresh
      (conn, refused) <- buildKhana h fresh `catch` \(ex :: SomeException) -> do
        removePathForcibly fresh
        case fromException ex of
          Just (Corrupt m) | not same, foldRefused `isPrefixOf` m -> throwIO (SchemaRefused (schemaRefused m))
          _                                                       -> throwIO ex
      closeKhana conn
      unless (null refused) $
        if same
          then do batches <- E.tailBatches ev
                  E.resetTailTo ev [ b | b <- batches, b `notElem` refused ]
          else do removePathForcibly fresh
                  throwIO (SchemaRefused (schemaRefused (show (length refused) ++ " logged batch(es) that the khana refuses (none was cut)")))
      placeFreshKhana h fresh
      openKhana (hRuntime h) (hcKhanaBackend (hCfg h)) (khanaDir h) (hSchema h)
    schemaRefused why = "the schema cannot be applied to this world: " ++ why
      ++ ".  The khana and the log were left as they were; open it again with the schema the khana was made with"
    catchUp conn fs = do
      top <- newIORef fs
      E.eventsAfterEach ev fs (foldGroup top conn)
      batches <- E.tailBatches ev
      fs' <- readIORef top
      refused <- foldTail conn fs' batches
      -- a logged batch the khana refuses was never acknowledged (see 'write'): take it out of the log
      unless (null refused) $ E.resetTailTo ev [ b | b <- batches, b `notElem` refused ]

-- | Fold one group of sealed events into the khana and remember the largest seq seen (what 'applyEvents'
-- wrote last), so nobody has to ask the khana again.
foldGroup :: IORef Word64 -> Khana -> [Event] -> IO ()
foldGroup top conn evs = do
  applyBatched 2000 conn evs
  modifyIORef' top (\m -> foldl (\a e -> max a (evSeq e)) m evs)

-- | Fold unsealed batches (those the khana has not seen: seq after @fs@) and return the ones it refused.
-- All of them go in one transaction first (one round trip, one fsync); only if the khana refuses that,
-- they are tried one by one to find the batch (or batches) it will not take.  A refused transaction
-- leaves the khana untouched, so the second pass starts from where the first one did.
foldTail :: Khana -> Word64 -> [[Event]] -> IO [[Event]]
foldTail conn fs batches = case [ b | b <- batches, evSeq (last b) > fs ] of
  []  -> pure []
  [b] -> one b
  bs  -> do
    ok <- try (applyEvents conn (concat bs))
    case ok of
      Right ()                  -> pure []
      Left e | replayInterrupted e -> throwIO e
      Left (_ :: SomeException) -> concat <$> mapM one bs
  where
    one b = do
      ok <- try (applyEvents conn b)
      case ok of
        Right () -> pure []
        Left e | replayInterrupted e -> throwIO e
        Left (_ :: SomeException) -> pure [b]

    -- Neither a legacy type mismatch nor a lost backend proves a logged
    -- transaction was refused. Never trim the tail on either failure.
    replayInterrupted e
      | Just (SchemaRefused _) <- fromException e = True
      | KhanaFailed _ <- writeErrorFromException e = True
      | Just (_ :: SomeAsyncException) <- fromException e = True
      | otherwise = False

-- | Build a fresh khana in @target@ from every event we know (chunks, then the tail's batches).
-- Returns the open khana and the tail batches it refused.
buildKhana :: Hosi -> FilePath -> IO (Khana, [[Event]])
buildKhana h target = do
  let ev = hEvents h
  conn <- openKhana (hRuntime h) (hcKhanaBackend (hCfg h)) target (hSchema h)
  let replay = forReplay (hcLegacyReplay (hCfg h)) conn
  (do top <- newIORef 0
      E.eventsAfterEach ev 0 (foldGroup top replay)
      mgen <- E.eraseGeneration ev                     -- the events left the erased ids out, so this khana is up to date with them
      when (mgen > 0) (setEraseGen conn mgen)
      batches <- E.tailBatches ev
      top' <- readIORef top
      refused <- foldTail replay top' batches
      setSchemaMark conn (hSchema h)                   -- whole: say which schema it was folded under
      pure (conn, refused)) `onException` closeKhana conn

-- ---------------------------------------------------------------------------
-- Writing

data WriteReport = WriteReport
  { wrTemps    :: M.Map Int HosiId     -- ^ the fresh id given to each @Tmp n@
  , wrFirstSeq :: Word64
  , wrLastSeq  :: Word64
  , wrSealed   :: Bool                 -- ^ this write pushed the tail over its limit and a seal ran
  } deriving Show

-- | Write a batch, atomically.  The order of things:
--
-- 1. 'E.record': give fresh ids to the @Tmp@ placeholders, number the events, append the
--    batch to the tail and fsync (now it is durable);
-- 2. fold it into the khana in one transaction (this is also where bad input is found:
--    the wrong type for an attribute, a unique value taken twice, ...);
-- 3. if step 2 refused, 'E.rollback' cuts the batch back out of the tail and we throw
--    'WriteRejected': the log never keeps a batch the khana cannot take.  Otherwise 'E.commit'.
--    A refusal is one the khana reported (a bad value, a taken unique); a transport failure is
--    /not/ a refusal.  It may still have committed, so its events stay in the log (step 1 already
--    made them durable) and the khana is made to agree with them at the next call ('markRecovery'):
--    committed facts are never left without the events that replay them.
--
-- A crash between 1 and 2 is repaired at the next 'openHosi' (the batch is folded then,
-- or dropped if the khana refuses it).  Nothing was acknowledged, so either is fair.
write :: Hosi -> [Op] -> IO WriteReport
write h ops = E.withEventsLock (hEvents h) (writeLocked h ops)

-- | 'write', but only if every condition still holds in "now".  The conditions are checked with the
-- events lock held, and the batch goes in under the same lock, so no other writer can come between
-- the look and the write: what 'getEntity' showed is what the check sees.
--
-- * @Right report@: the conditions held, and the batch was written (as 'write' does).
-- * @Left conds@: these conditions did not hold (in the order given), and nothing was written (no seq
--   was used).  Read again and try again.  It is the caller's retry, not ours: this is for
--   "add one to the likes", "only if nobody has taken it", "set it up once".
-- * Bad input is an exception, as in 'write' (and a condition on a reserved id, up to 1, is a 'BadArgument').
--   If the conditions fail and the batch is also bad, you hear about the conditions first.
--
-- 'writeMany' has no conditions: a later batch may depend on what an earlier one did.
writeIf :: Hosi -> [Cond] -> [Op] -> IO (Either [Cond] WriteReport)
writeIf h conds ops = E.withEventsLock (hEvents h) $ do
  ensureKhanaLocked h
  forM_ conds $ \c -> do
    when (condId c <= 1) $
      throwIO (BadArgument ("writeIf: " ++ show (condId c) ++ " is not an entity id"))
    forM_ (condProblem (hSchema h) c) $ throwIO . BadArgument . ("writeIf: " ++)
  failed <- failedConds h conds
  if null failed then Right <$> writeLocked h ops else pure (Left failed)

condId :: Cond -> HosiId
condId (Holds i _ _) = i
condId (Lacks i _ _) = i
condId (Unset i _)   = i

-- | The conditions that do not hold now, in order.  One read of the khana, for all the entities named.
failedConds :: Hosi -> [Cond] -> IO [Cond]
failedConds _ [] = pure []
failedConds h conds = do
  conn <- readIORef (hKhana h)
  let ids = S.toAscList (S.fromList (map condId conds))
  facts <- M.fromList . zip ids <$> khanaEntities conn ids
  let valuesOf i a = M.findWithDefault [] a (M.findWithDefault M.empty i facts)
      holds c = case c of
        Holds i a v -> v `elem` valuesOf i a
        Lacks i a v -> v `notElem` valuesOf i a
        Unset i a   -> null (valuesOf i a)
  pure (filter (not . holds) conds)

-- | Values of a unique attribute to entity ids.  Only the configured primary key uses the
-- in-process positive cache: hosigraph makes it immutable, so a hit cannot go stale except through
-- 'erase' (which clears the cache).  Other unique attributes may change and are always asked of the khana.
lookupValuesCached :: Hosi -> Khana -> Keyword -> [Value] -> IO (M.Map Value HosiId)
lookupValuesCached h conn a vs0 = case hcPrimaryKey (hCfg h) of
  Just pk | pkAttr pk == a -> do
    cached <- cachedPrimaryIds h vs
    let missing = [ v | v <- vs, v `M.notMember` cached ]
    found <- if null missing then pure M.empty else khanaLookupValues conn a missing
    cachePrimaryIds h (M.toList found)
    pure (M.union found cached)
  _ -> khanaLookupValues conn a vs
  where vs = nub vs0

-- | What the cache holds of these ids; a hit counts as a use.
cachedPrimaryIds :: Hosi -> [Value] -> IO (M.Map Value HosiId)
cachedPrimaryIds h vs = atomicModifyIORef' (hPrimaryIds h) (lookupLru vs)

-- | Keep positive primary-id resolutions, under the configured bound.
cachePrimaryIds :: Hosi -> [(Value, HosiId)] -> IO ()
cachePrimaryIds _ [] = pure ()
cachePrimaryIds h found = atomicModifyIORef' (hPrimaryIds h) (\old -> (insertLru found old, ()))

-- | Cache the primary ids that a committed batch assigned.  The batch was validated before it was
-- logged, so a @Tmp@ here has exactly one primary id and 'rcTemps' has its internal id.
rememberPrimaryIds :: Hosi -> [Op] -> Recorded -> IO ()
rememberPrimaryIds h ops rec = case hcPrimaryKey (hCfg h) of
  Nothing -> pure ()
  Just pk -> do
    let a = pkAttr pk
        assigned = concatMap one ops
        one op = case op of
          Create r a' (Lit v) | a' == a -> case r of
            Tmp n -> [ (v, rcTemps rec M.! n) | M.member n (rcTemps rec) ]
            Id i  -> [(v, i)]
            Lookup _ _ -> []
          _ -> []
    cachePrimaryIds h assigned

clearPrimaryIds :: Hosi -> IO ()
clearPrimaryIds h = case hcPrimaryKey (hCfg h) of
  Nothing -> pure ()
  Just _  -> atomicModifyIORef' (hPrimaryIds h) (\old -> (clearLru old, ()))

-- | A public lookup of the primary-key cache.  Hits do not take the events lock.  A miss takes the events lock,
-- re-checks, and only then asks the khana: writes and erases already mutate the khana under that lock,
-- so no stale pre-erase positive mapping can be inserted after 'erase' clears the cache.
lookupPrimaryValuesPublic :: Hosi -> Keyword -> [Value] -> IO (M.Map Value HosiId)
lookupPrimaryValuesPublic h a vs = do
  void (readKhana h)
  cached <- cachedPrimaryIds h vs
  if all (\v -> M.member v cached) vs
    then pure cached
    else E.withEventsLock (hEvents h) $ do
      ensureKhanaLocked h
      conn <- readIORef (hKhana h)
      lookupValuesCached h conn a vs

refsOfOp :: Op -> [Ref]
refsOfOp (Create r _ v) = r : refsOfVal v
refsOfOp (Delete r _ v) = r : refsOfVal v

refsOfVal :: Val -> [Ref]
refsOfVal (RefTo r) = [r]
refsOfVal _         = []

batchHasLookup :: [Op] -> Bool
batchHasLookup ops = not (null [ () | Lookup _ _ <- concatMap refsOfOp ops ])

-- | A lookup, or a write of the primary key of an existing internal id, can depend on what an
-- earlier batch of the same 'writeMany' did.  Those cases take the sequential path below.
writeManyNeedsSequence :: Hosi -> [[Op]] -> Bool
writeManyNeedsSequence h opss
  | length opss < 2 = False
  | any batchHasLookup opss = True
  | otherwise = case hcPrimaryKey (hCfg h) of
      Nothing -> False
      Just pk -> any (any (primaryOfExisting (pkAttr pk))) opss
  where
    primaryOfExisting a op = case op of
      Create (Id _) a' _ -> a' == a
      Delete (Id _) a' _ -> a' == a
      _                  -> False

-- | Resolve every lookup ref of a batch against the khana.  A lookup names a unique attribute and
-- its value, so the public id of an entity (or any other unique name) can be used without seeing
-- the internal id.  The events themselves still store the internal id.
resolveLookupRefs :: Hosi -> [Op] -> IO (Either HosiError [Op])
resolveLookupRefs h ops
  | null lookups = pure (Right ops)
  | Just why <- listToMaybe (mapMaybe lookupProblem lookups) = pure (Left (BadArgument ("write: " ++ why)))
  | otherwise = do
      conn <- readIORef (hKhana h)
      foundParts <- forM (M.toAscList grouped) $ \(a, vs) -> do
        found <- lookupValuesCached h conn a vs
        pure [ ((a, v), e) | (v, e) <- M.toList found ]
      let found = M.fromList (concat foundParts)
          missing = [ (a, v) | (a, v) <- lookups, (a, v) `M.notMember` found ]
      case missing of
        ((a, v) : _) -> pure (Left (WriteRejected ("write: no entity has " ++ show a ++ " " ++ T.unpack (renderValue v))))
        []           -> pure (Right (map (rewrite found) ops))
  where
    lookups = nub [ (a, v) | op <- ops, Lookup a v <- refsOfOp op ]
    grouped = M.fromListWith (++) [ (a, [v]) | (a, v) <- lookups ]
    lookupProblem (a, v) = case M.lookup a (hSchema h) of
      Nothing -> Just (show a ++ " is not a unique attribute of the schema, so it cannot name an entity")
      Just s
        | asUnique s == NotUnique -> Just (show a ++ " is not unique, so it cannot name one entity")
        | asType s /= TAny && not (valueFits (asType s) v) ->
            Just (show a ++ " holds " ++ show (asType s) ++ ", and " ++ T.unpack (renderValue v) ++ " is not one")
        | otherwise -> Nothing
    rewrite found op = case op of
      Create r a v -> Create (rewriteRef found r) a (rewriteVal found v)
      Delete r a v -> Delete (rewriteRef found r) a (rewriteVal found v)
    rewriteVal _ (Lit v)     = Lit v
    rewriteVal found (RefTo r) = RefTo (rewriteRef found r)
    rewriteRef found r = case r of
      Lookup a v -> Id (found M.! (a, v))
      _          -> r
    refsOfOp (Create r _ v) = r : refsOfVal v
    refsOfOp (Delete r _ v) = r : refsOfVal v
    refsOfVal (RefTo r) = [r]
    refsOfVal _         = []

-- | Check the primary-key rules of a batch whose lookup refs have already been resolved.
validatePrimaryKey :: Hosi -> [Op] -> IO (Either HosiError ())
validatePrimaryKey h ops = case hcPrimaryKey (hCfg h) of
  Nothing -> pure (Right ())
  Just pk -> do
    let a = pkAttr pk
        creates = [ (r, v) | Create r a' v <- ops, a' == a ]
        litCreates = [ (r, v) | (r, Lit v) <- creates ]
        badShapes = [ () | (_, RefTo _) <- creates ]
        badTypes = [ v | (_, v) <- litCreates, not (valueFits (pkType pk) v) ]
        deletes = [ () | Delete _ a' _ <- ops, a' == a ]
        tmpSubjects = nub [ n | op <- ops, Tmp n <- [subjectOfOp op] ]
        tmpProblem n = case [ v | (Tmp n', v) <- litCreates, n' == n ] of
          [_] -> Nothing
          []  -> Just ("a new entity (Tmp " ++ show n ++ ") has no primary id " ++ show a ++ " in its batch")
          _   -> Just ("a new entity (Tmp " ++ show n ++ ") is given primary id " ++ show a ++ " more than once")
        tmpProblems = mapMaybe tmpProblem tmpSubjects
        conflicts = [ (r, v) | (r, v) <- litCreates, (r', v') <- litCreates, r == r', v /= v' ]
        staticProblem =
          if not (null deletes) then Just (show a ++ " is a primary id and cannot be deleted")
          else if not (null badShapes) then Just (show a ++ " is a primary id and has to be a literal, not a reference")
          else case badTypes of
            v : _ -> Just (show a ++ " holds " ++ show (pkType pk) ++ ", and " ++ T.unpack (renderValue v) ++ " is not one")
            [] -> case (tmpProblems, conflicts) of
              (p : _, _) -> Just p
              (_, (r, v) : _) -> Just ("primary id " ++ show a ++ " of " ++ show r ++ " is given as " ++ T.unpack (renderValue v) ++ " and as another value in one batch")
              _ -> Nothing
    retired <- E.retiredAmong (hEvents h) [ v | (_, v) <- litCreates ]
    case staticProblem of
      Just why -> pure (Left (WriteRejected ("write: " ++ why)))
      Nothing | v : _ <- retired ->
        pure (Left (WriteRejected ("write: primary id " ++ show a ++ " " ++ T.unpack (renderValue v)
                                   ++ " belonged to an entity that was erased; it is not given again")))
      Nothing  -> do
        let assignments = [ (i, v) | (Id i, v) <- litCreates ]
        if null assignments then pure (Right ()) else do
          conn <- readIORef (hKhana h)
          entities <- khanaEntities conn (map fst assignments)
          let changed = [ (i, old, new)
                        | ((i, new), entity) <- zip assignments entities
                        , old <- M.findWithDefault [] a entity, old /= new ]
          pure $ case changed of
            [] -> Right ()
            ((i, old, new) : _) -> Left (WriteRejected ("write: entity " ++ show i ++ " already has primary id " ++ show a ++ " "
                                        ++ T.unpack (renderValue old) ++ "; it cannot become " ++ T.unpack (renderValue new)))
  where
    subjectOfOp (Create r _ _) = r
    subjectOfOp (Delete r _ _) = r

-- | Resolve lookups and check the primary-key rules of one batch.
prepareBatch :: Hosi -> [Op] -> IO (Either HosiError [Op])
prepareBatch h ops
  -- A composite tuple is the khana's own, made from its parts.  Another value given to one is refused here, before
  -- anything is logged, on every backend: a refusal later, by the khana, would leave the batch in the log until it
  -- was rolled back, and a crash in between would have it replayed.  (A tuple value is refused as a 'BadArgument' when
  -- the events are planned, also before anything is logged.)
  | a : _ <- [ a | op <- ops, let (a, v) = opAttrVal op, notTupleValue v, maybe False (not . null . asTuple) (M.lookup a (hSchema h)) ] =
      pure (Left (WriteRejected ("write: " ++ show a ++ " is a composite tuple, made by the khana from its parts, and is not written (Can't modify tuple attrs directly)")))
  where opAttrVal (Create _ a v) = (a, v)
        opAttrVal (Delete _ a v) = (a, v)
        notTupleValue (Lit (VTuple _)) = False
        notTupleValue _ = True
prepareBatch h ops = do
  resolved <- resolveLookupRefs h ops
  case resolved of
    Left e -> pure (Left e)
    Right ops' -> do
      ok <- validatePrimaryKey h ops'
      pure (ops' <$ ok)


-- | Turn an exception raised while applying a write to the khana into the public error kind.
-- Datalevin's unique-constraint text is parsed once here, so hosts do not have to match strings.
writeErrorFromException :: SomeException -> HosiError
writeErrorFromException ex
  | Just (attr, holder) <- uniqueViolationOf msg = WriteUniqueViolation attr holder msg
  | backendFailure msg = KhanaFailed msg
  | otherwise = WriteRejected msg
  where
    msg = displayException ex

-- | The error a retained-or-refused write reports.  An uncertain write kept its events, so it is
-- not a refusal: 'UncertainWrite' says so.  A certain refusal reports what the khana said.
writeErrorFor :: SomeException -> HosiError
writeErrorFor ex
  | uncertainWrite ex = UncertainWrite (displayException ex)
  | otherwise         = writeErrorFromException ex

backendFailure :: String -> Bool
backendFailure msg = any (`isInfixOf` msg)
  [ "stopped answering", "no answer within", "cannot start", "end of output before the prompt", "could not open the pipes", "an answer we did not expect" ]

-- | Parse Datalevin's unique-constraint message.  Its shape is:
-- @Cannot add #datalevin/Datom [<entity> :<attr> <value>] because of unique constraint: <holder>@.
uniqueViolationOf :: String -> Maybe (Maybe Keyword, Maybe HosiId)
uniqueViolationOf msg0 = do
  let packed0 = T.pack msg0
      packed = maybe packed0 id (T.stripPrefix "dtlv: " packed0)
  rest0 <- T.stripPrefix "Cannot add #datalevin/Datom [" packed
  let beforeAttr = T.dropWhile (== ' ') (T.dropWhile (/= ' ') rest0)
      attrTok = T.takeWhile (/= ' ') beforeAttr
      attr = Keyword <$> T.stripPrefix ":" attrTok
      (throughMarker, suffix) = T.breakOnEnd "] because of unique constraint: " rest0
      holder = readMaybe (T.unpack (T.takeWhile isDigit suffix))
  if T.null attrTok || T.null throughMarker then Nothing else Just (attr, holder)

-- | 'write' without taking the lock (the caller holds it).
writeLocked :: Hosi -> [Op] -> IO WriteReport
writeLocked h ops0 = do
  ensureKhanaLocked h
  ops <- either throwIO pure =<< prepareBatch h ops0
  forM_ (batchProblem (hSchema h) ops) $ throwIO . WriteRejected
  rec <- E.record ev ops
  conn <- readIORef (hKhana h)
  applied <- try (applyEvents conn (rcEvents rec))
  case applied of
    Left (ex :: SomeException) -> do
      markRecovery h ex
      if uncertainWrite ex
        then do
          -- A transport failure is not a refusal: the khana may have committed the batch before its
          -- answer was lost.  The events are already durable, and they are the truth a recovery
          -- folds from, so they stay in the log; the next call makes the khana agree with
          -- them.  (If they were cut instead, committed facts would have no retained events, and
          -- the rebuilt khana would silently diverge.)  The batch was never acknowledged, so its
          -- seqs are remembered: if a rebuild finds the khana still refuses it, it was never the
          -- caller's fact and may be cut, not kept as corruption.
          E.commit ev rec
          rememberPrimaryIds h ops rec
          modifyIORef' (hUncertainSeqs h) (S.union (S.fromList (map evSeq (rcEvents rec))))
          throwIO (UncertainWrite (displayException ex))
        else do
          E.rollback ev rec
          throwIO (writeErrorFromException ex)
    Right () -> do
      E.commit ev rec
      rememberPrimaryIds h ops rec
      mirrorLive h
  -- a batch kept after a lost reply must be folded or cut while it is still in the tail, so do not
  -- seal while one waits for recovery (here there is none: 'ensureKhanaLocked' resolved it already)
  uncertain <- readIORef (hUncertainSeqs h)
  due <- if S.null uncertain then E.sealDue ev else pure False
  when due (void (E.sealNow ev))
  pure (reportOf rec due)
  where ev = hEvents h

-- A transport failure does not tell us whether the khana committed. Return
-- the failed write promptly; repair from the authoritative log before using
-- that khana again. Recovery runs under the events lock and is retryable.
markRecovery :: Hosi -> SomeException -> IO ()
markRecovery h ex = when (uncertainWrite ex) (writeIORef (hNeedsRecovery h) True)

uncertainWrite :: SomeException -> Bool
uncertainWrite ex =
  -- A unique violation is a refusal, not a transport failure: the batch was not applied, so nothing is
  -- uncertain.  Check it before the substring scan, because the message echoes the refused value, which
  -- can itself carry a phrase 'backendFailure' looks for.
  maybe (backendFailure msg) (\_ -> False) (uniqueViolationOf msg) ||
  case fromException ex :: Maybe SomeAsyncException of
    Just _ -> True
    Nothing -> False
  where
    msg = displayException ex

-- | If a failed exchange left the khana in doubt, make it agree with the log again.  The caller holds the events lock.
--
-- First in place ('catchUpLocked'): the khana says which batches it holds, so only what it lacks is folded, and that
-- costs the tail, not the world.  Only when that cannot be done (the khana holds a batch the log does not, has not
-- followed an erase, is empty, or refuses a batch it should take) is it made again from every event
-- ('rebuildKhanaLocked').  A backend that still does not answer is the caller's error, and the next call tries again.
ensureKhanaLocked :: Hosi -> IO ()
ensureKhanaLocked h = do
  pending <- readIORef (hNeedsRecovery h)
  when pending $ do
    r <- try (catchUpLocked h)
    case r of
      Right True  -> pure ()
      Right False -> rebuildKhanaLocked h
      Left (ex :: SomeException)
        | uncertainWrite ex -> throwIO ex             -- still not answering (or we are being stopped): nothing to decide yet
        | otherwise         -> rebuildKhanaLocked h

-- | Make the live khana agree with the log in place, after a lost reply.  'True' when it agrees now; 'False' when it
-- cannot be done in place, and nothing was cut from the log.
--
-- Why this is enough: 'applyEvents' moves the folded seq in the same transaction as the facts, so after a lost reply
-- the folded seq says whether that transaction committed.  The batches kept after a lost reply are in the log (they
-- were never cut), so "everything after the folded seq" is exactly what the khana lacks.  A khana whose folded seq is
-- /ahead/ of the log holds a batch the log does not: that one is made again from the events.
--
-- The tail goes in as /one/ transaction, all of it or none.  If the khana refuses it, the full rebuild sorts out which
-- batch it refuses (beside the live khana).  Folding batch by batch here could commit a later batch over a refused
-- earlier one, and the folded seq would then step over the refused one at the next try, if this one were interrupted
-- before the cut.
catchUpLocked :: Hosi -> IO Bool
catchUpLocked h = do
  conn <- readIORef (hKhana h)
  (fs, gen) <- khanaStanding conn
  lastS <- E.lastSeq ev
  mgen <- E.eraseGeneration ev
  if fs > lastS || gen /= mgen || (fs == 0 && lastS > 0) then pure False else do
    let replay = forReplay (hcLegacyReplay (hCfg h)) conn
    top <- newIORef fs
    E.eventsAfterEach ev fs (foldGroup top replay)
    batches <- E.tailBatches ev
    fs' <- readIORef top
    applyEvents replay (concat [ b | b <- batches, evSeq (last b) > fs' ])   -- a refusal goes up, and 'ensureKhanaLocked' rebuilds
    writeIORef (hNeedsRecovery h) False
    writeIORef (hUncertainSeqs h) S.empty
    pure True
  where
    ev = hEvents h

readKhana :: Hosi -> IO Khana
readKhana h = do
  pending <- readIORef (hNeedsRecovery h)
  when pending $ E.withEventsLock (hEvents h) (ensureKhanaLocked h)
  readIORef (hKhana h)

reportOf :: Recorded -> Bool -> WriteReport
reportOf rec sealed = WriteReport (rcTemps rec) (evSeq (head (rcEvents rec))) (evSeq (last (rcEvents rec))) sealed

-- | Write several batches at once.  Each batch is its own batch, as if you had called 'write' for
-- it (its own @Tmp@ names, all of it or none of it).  The answers come in the order given.
--
-- Most batches can still share the cost: one append and one fsync of the log, one transaction in
-- the khana.  A lookup, or a write of the primary key of an existing internal id, can depend on an
-- earlier batch; when one appears, the batches are written one after another under the same lock so
-- that dependency means what it means in separate 'write' calls.
--
-- * A batch that is not valid (empty, or a reserved id) is a @Left 'BadArgument'@ in its place and
--   the others still go in.
-- * If the khana refuses the whole lot on the shared path, everything is cut back out of the log
--   and the batches are written one by one, as 'write' would: the ones the khana accepts are in,
--   and each one it refuses is a @Left@ of the write error (WriteRejected, WriteUniqueViolation, or KhanaFailed).  (A single valid batch is not tried twice.)
-- * If the backend loses the reply, the shared transaction is not retried. The rolled-back log
--   is used to repair the khana before its next use.
-- * On the shared path, a seal that falls due happens once, after the last batch (that report has
--   'wrSealed').  On the sequential path each batch reports what it sealed, as 'write' does.
-- * A crash in the middle leaves a prefix of the batches or none, never half of one; nothing was
--   acknowledged, so the recovery at open is as for 'write'.
writeMany :: Hosi -> [[Op]] -> IO [Either HosiError WriteReport]
writeMany h opss = E.withEventsLock (hEvents h) $
  if writeManyNeedsSequence h opss
    then mapM (\ops -> try (writeLocked h ops)) opss
    else writeManyBatched h opss

-- | The shared-log/shared-transaction path of 'writeMany'.  The caller holds the events lock.
writeManyBatched :: Hosi -> [[Op]] -> IO [Either HosiError WriteReport]
writeManyBatched h opss = do
  ensureKhanaLocked h
  -- a batch the types or the primary-key rules refuse is not logged at all; the others go on without it
  prepared <- mapM (prepareBatch h) opss
  let preparedOps = zipWith (\ops p -> either (const ops) id p) opss prepared
      checked = [ case p of
                    Left e    -> Left e
                    Right ops -> maybe (Right ops) (Left . WriteRejected) (batchProblem (hSchema h) ops)
                | p <- prepared ]
  recorded <- E.recordMany ev [ ops | Right ops <- checked ]
  let recs = inPlace checked recorded
  case [ r | Right r <- recs ] of
    [] -> pure [ Left e | Left e <- recs ]
    good -> do
      conn <- readIORef (hKhana h)
      applied <- try (applyEvents conn (concatMap rcEvents good))
      case applied of
        Right () -> do
          mapM_ (E.commit ev) good
          forM_ (zip checked recs) $ \x -> case x of
            (Right ops, Right r) -> rememberPrimaryIds h ops r
            _                    -> pure ()
          mirrorLive h
          uncertain <- readIORef (hUncertainSeqs h)
          due <- if S.null uncertain then E.sealDue ev else pure False
          when due (void (E.sealNow ev))
          let lastGood = last good
          pure [ fmap (\r -> reportOf r (due && sameRec r lastGood)) x | x <- recs ]
        Left (ex :: SomeException) -> do
          markRecovery h ex
          if uncertainWrite ex
            then do
              -- As in 'writeLocked': the transaction may have committed before its answer was lost,
              -- so the recorded batches stay in the log and the next call makes the khana
              -- agree.  (The transaction applies all of them or none.)  None was acknowledged, so
              -- their seqs are remembered: a rebuild that still refuses one may cut it, not corrupt.
              mapM_ (E.commit ev) good
              forM_ (zip checked recs) $ \x -> case x of
                (Right ops, Right r) -> rememberPrimaryIds h ops r
                _                    -> pure ()
              modifyIORef' (hUncertainSeqs h)
                (S.union (S.fromList [ evSeq e | r <- good, e <- rcEvents r ]))
            else E.rollback ev (head good)                -- cuts out every recorded batch
          if uncertainWrite ex || length good == 1
            then pure [ either Left (const (Left (writeErrorFor ex))) x | x <- recs ]
            else forM (zip preparedOps recs) $ \(ops, x) -> case x of
                     Left e  -> pure (Left e)
                     Right _ -> try (writeLocked h ops)
  where
    ev = hEvents h
    sameRec a b = rcSizeBefore a == rcSizeBefore b
    inPlace (Left e : cs) rs       = Left e : inPlace cs rs
    inPlace (Right _ : cs) (r : rs) = r : inPlace cs rs
    inPlace _ _                    = []

-- | What is wrong with a batch by the types of the schema.  This is checked before the batch is logged: Datalevin
-- accepts a bare string for a keyword attribute, but the fact is then incorrectly indexed (a later lookup can throw a
-- ClassCastException), and a string that reached a UUID attribute as a retraction would stop all its later writes.
batchProblem :: Schema -> [Op] -> Maybe String
batchProblem sch ops = listToMaybe (mapMaybe problem ops)
  where
    problem op = case op of
      Create _ a v -> written a v
      Delete _ a v -> written a v
    written a (Lit v)   = typeProblem sch a v
    written a (RefTo _) = case asType <$> M.lookup a sch of
      Just TRef -> Nothing
      Just TAny -> Nothing
      Just t    -> Just (show a ++ " holds " ++ show t ++ ", and a reference is not one")
      Nothing   -> Nothing

condProblem :: Schema -> Cond -> Maybe String
condProblem sch c = case c of
  Holds _ a v -> typeProblem sch a v
  Lacks _ a v -> typeProblem sch a v
  Unset _ _   -> Nothing

typeProblem :: Schema -> Keyword -> Value -> Maybe String
typeProblem sch a v = case asType <$> M.lookup a sch of
  Just TAny -> Nothing
  Just t | valueFits t v -> Nothing
         | otherwise     -> Just (show a ++ " holds " ++ show t ++ ", and " ++ T.unpack (renderValue v) ++ " is not one")
  Nothing -> Nothing

-- | Freeze the tail into hot chunks: one chunk per (kind, creation month of the entity).
-- Returns 'Nothing' if the tail is empty.
--
-- Recovery runs first: a batch kept after a lost reply must be folded or cut while it is still in
-- the tail, and a sealed one is neither.
seal :: Hosi -> IO (Maybe SealReport)
seal h = E.withEventsLock (hEvents h) $ do
  ensureKhanaLocked h
  E.sealNow (hEvents h)

-- | Copy this open world into @dir@, so that 'openHosi' on @dir@ gives it as it was at one moment.  Only the events
-- are copied (@dir\/events@): the khana is made from them at that open.  Reads and writes go on; writes wait for the
-- last step only.  'BadArgument' when @dir\/events@ is there already.  See 'Hosigraph.Internal.Events.backupEvents'.
backup :: Hosi -> FilePath -> IO BackupDone
backup h dir = do
  -- reconcile pending writes first: a batch kept after a lost reply must be folded or cut before it
  -- is copied, or a restore that folds it onto a refusing khana cannot open the copy
  E.withEventsLock (hEvents h) (ensureKhanaLocked h)
  E.backupEvents (hEvents h) (dir </> "events")

-- ---------------------------------------------------------------------------
-- Erasing

-- | What to erase.  Several can be given to one 'erase'; they are joined.
data Erasure
  = EraseIds [HosiId]               -- ^ these entities (a post the user deletes later).  An id of the reserved ones (up to 1) is an error.
  | EraseRange HosiId HosiId        -- ^ every id from the first to the last, inclusive.  The reserved ids in it are left out.
  | EraseBetween UTCTime UTCTime    -- ^ every entity /created/ in @[from, to)@ (UTC).  An id is a creation time, so this is one range.
                                    --   It is the entity's creation time, not the time of an event: an edit made today to an old post
                                    --   is in the old month, so erasing that month takes the whole post.
  | EraseOwnedBy [Keyword] [HosiId] (Maybe (UTCTime, UTCTime))
                                    -- ^ every entity that has, in a Create event, one of these attributes with one of these
                                    --   ids as its value (@EraseOwnedBy [\"post/author\", \"media/owner\"] [account] Nothing@): the
                                    --   things an account owns, however far apart in time, and the ones it already deleted (their
                                    --   Creates are still in the chunks).  The window, if given, is on the entity's creation
                                    --   time, as in 'EraseBetween'.  hosigraph does not know what the attributes mean: the caller
                                    --   names them.  The account itself is not an owned thing; add @EraseIds [account]@.  It reads
                                    --   every Create chunk the window reaches, under the lock.  What other entities say about
                                    --   an erased one (a reply to a post, a mention) stays as a number.
  | EraseOwnedThrough [[Keyword]] [HosiId] -- ^ ordered ownership levels, all scanned before a single erase
  deriving (Eq, Show)

-- | What an 'erase' did.
data EraseReport = EraseReport
  { erGeneration :: Int          -- ^ the world's erase generation now (unchanged when there was nothing new to erase)
  , erDropped    :: [String]     -- ^ chunks taken out of the world whole: the erase covered every id they could hold
  , erRecorded   :: [String]     -- ^ chunks that got an erase record
  , erRetracted  :: Integer      -- ^ facts taken out of "now"
  , erOwned      :: [HosiId]     -- ^ the ids the 'EraseOwnedBy' parts matched, in order (also the ones erased before): for an audit line, or as the
                                 --   owners of a second call (\"the media of those posts\").  Empty when there was none.
  } deriving Show

-- | Make these entities gone: from the events (no more history, no more fold into "now"), and from "now".
-- It is one call, one new manifest, however many 'Erasure's there are.  The order, under the events lock:
--
-- 1. seal the tail ("Hosigraph.Internal.Events.eraseNow": a record cannot reach the tail), then write the records,
--    drop the chunks the erase covers whole, and swap the manifest: /that is the commit point/;
-- 2. take the entities' own facts out of the khana, and write the erase generation in the same transaction.
--
-- A crash before 1's swap: nothing happened (the seal stands on its own).  A crash after it and before 2 is
-- over: the khana's erase generation is behind the manifest's, so 'openHosi' makes the khana again from the
-- events, which leave the erased ids out.  If 2 fails without a crash, the erase is committed all the same and
-- the exception says what the khana did; reopening (or 'rebuildKhana') repairs it.
--
-- What does not go: a fact of /another/ entity that holds an erased id as its value (a reply, a mention).
-- It is a number that points at nothing.  And a write to an erased entity is refused ('BadArgument')
-- for as long as its chunk still has the record; a chunk dropped whole leaves no record, so there the id is free again.
erase :: Hosi -> [Erasure] -> IO EraseReport
erase h erasures = eraseWithAudit h erasures (\_ -> pure ())

-- | 'erase', with a callback given the owned ids after they have been found and before anything is
-- erased.  The events lock is already held, so the callback sees the same world the erase acts on.
-- This lets a translation layer remember names that the erase is about to make unrecoverable.
eraseWithAudit :: Hosi -> [Erasure] -> ([HosiId] -> IO ()) -> IO EraseReport
eraseWithAudit h erasures auditOwned = do
  (named, questions) <- either throwIO pure (eraseSetOf erasures)
  E.withEventsLock ev $ do
    ensureKhanaLocked h
    held <- E.chunksHeld ev
    when held $ throwIO (BadArgument "erase: a live backfill is reading the chunks; swap it in or let it go first.  Nothing was touched")
    -- the owned things are asked of the events now, under the lock, so that the answer is the one the erase acts on
    owned <- S.toAscList . S.fromList . concat <$> mapM scan questions
    auditOwned owned
    let set = E.withoutReserved (Erase.union named (Erase.fromIds owned))
    if Erase.null set then (\g -> EraseReport g [] [] 0 owned) <$> E.eraseGeneration ev else do
      -- the public ids of what goes are kept (as digests) in the same swap, so that no new entity is given one
      retire <- maybe (pure []) (\pk -> E.valuesErased ev (pkAttr pk) set) (hcPrimaryKey (hCfg h))
      done <- E.eraseNowRetiring ev set retire
      let gen = E.edGeneration done
      if null (E.edDropped done) && null (E.edRecorded done)
        then pure (EraseReport gen [] [] 0 owned)               -- nothing in the world was left to erase
        else do
          conn <- readIORef (hKhana h)
          clearPrimaryIds h
          n <- eraseRanges conn gen (Erase.toRanges set)
          pure (EraseReport gen (E.edDropped done) (E.edRecorded done) n owned)
  where
    ev = hEvents h
    scan (levels, owners, ids) =
      fst <$> foldM (\(allOwned, parents) attrs -> do
        found <- E.ownedBy ev attrs parents ids
        pure (found ++ allOwned, found)) ([], owners) levels

-- | What the 'Erasure's name before anything is read: the ids they give outright, and the questions still to ask the
-- events (the attributes, the owners, and the range of ids created in the window).
eraseSetOf :: [Erasure] -> Either HosiError (Erase.EraseSet, [([[Keyword]], [HosiId], (HosiId, HosiId))])
eraseSetOf = foldM step (Erase.empty, [])
  where
    step (acc, qs) e = case e of
      EraseOwnedBy attrs owners window -> (\q -> (acc, qs ++ q)) <$> ownedQuestion [attrs] owners window
      EraseOwnedThrough levels owners  -> (\q -> (acc, qs ++ q)) <$> ownedQuestion levels owners Nothing
      _                                -> (\s -> (Erase.union acc s, qs)) <$> one e
    one (EraseIds is)
      | (i : _) <- filter (<= 1) is = Left (BadArgument ("erase: " ++ show i ++ " is not an entity id"))
      | otherwise                   = Right (Erase.fromIds is)
    one (EraseRange lo hi)
      | lo > hi   = Left (BadArgument "erase: the range ends before it starts")
      | otherwise = Right (Erase.fromRanges [(lo, hi)])
    one (EraseBetween from to)
      | to <= from = Left (BadArgument "erase: the time span ends before it starts")
      | otherwise  = Right (maybe Erase.empty (\r -> Erase.fromRanges [r]) (idRangeBetween from to))
    one (EraseOwnedBy _ _ _) = Right Erase.empty
    one (EraseOwnedThrough _ _) = Right Erase.empty
    ownedQuestion attrs owners window = case window of
      Nothing -> Right [(attrs, owners, (minBound, maxBound))]
      Just (from, to)
        | to <= from -> Left (BadArgument "erase: the time span ends before it starts")
        | otherwise  -> Right [ (attrs, owners, r) | Just r <- [idRangeBetween from to] ]      -- a window before the first id selects nothing

-- ---------------------------------------------------------------------------
-- Letting erased things go from the disk

data CleanOptions = CleanOptions
  { coMaxChunks :: Int          -- ^ rewrite at most this many chunks in this call (a host can call 'clean' a little at a time, in each quiet moment)
  }

-- | As many chunks as there are.
defaultCleanOptions :: CleanOptions
defaultCleanOptions = CleanOptions { coMaxChunks = maxBound }

data CleanReport = CleanReport
  { crRewritten    :: [(String, Maybe String)]   -- ^ each chunk that had an erase record, and the chunk written in its place ('Nothing': nothing of it was left)
  , crSkipped      :: [String]                    -- ^ chunks it gave up on because an erase changed them meanwhile; the next call finds them
  , crRecordsLeft  :: Int                         -- ^ chunks that still have an erase record (more than 0: call again)
  , crKhanaCleaned :: Bool                        -- ^ the khana was made into a new file, because the old one may still hold what erases took out
  , crKhanaRebuilt :: Bool                        -- ^ ...and it was folded again from the events, not copied: the quick way (a compacted copy) did not work (slow; look at why if it keeps happening), or the schema has a 'fulltext' attribute, which is always done so
  } deriving Show

-- | Make what 'erase' took out go from the disk.  'erase' hides an id at once (and its chunk's bytes stay in the chunk,
-- the retracted facts stay in the khana's file); this writes the chunks again without the erased events, and then
-- makes a new khana file, so that the erased values are in no file under the database directory.
--
-- 1. 'E.rewriteErased' for at most 'coMaxChunks' chunks (no lock is held across it: writes go on meanwhile);
-- 2. when no chunk has a record any more, and the khana file may still hold what an erase took out (its @clean-gen@ is
--    behind its @erase-gen@: this is also so when the erase only dropped whole chunks, which needs no rewrite), the
--    khana is made into a new file.  The quick way is a compacted copy of the khana (no replay: what is alive is
--    written, what was taken out is not); if the copy cannot be made, or does not agree with the khana (same folded
--    seq, same number of facts), the khana is folded again from the events, which leave the erased ids out
--    ('rebuildKhana'), and 'crKhanaRebuilt' says so.  A schema with a 'fulltext' attribute always takes the second
--    way: the index of words keeps the words of what was erased, in a compacted copy too.  This holds the events lock.
--
-- Nothing to do costs a look at the manifest and at one small fact in the khana.  There is no scheduler: call it when
-- the host is quiet.  Call it without holding any lock of this Hosi.
clean :: Hosi -> CleanOptions -> IO CleanReport
clean h opts = do
  done <- E.rewriteErased (hEvents h) (max 0 (coMaxChunks opts))
  (cleaned, rebuilt) <- if E.rwLeft done > 0 then pure (False, False) else E.withEventsLock (hEvents h) $ do
    ensureKhanaLocked h
    conn <- readIORef (hKhana h)
    cg <- cleanGenOf conn
    gen <- E.eraseGeneration (hEvents h)
    if cg >= gen then pure (False, False)
    else if any asFulltext (M.elems (hSchema h)) then rebuildKhanaLocked h >> pure (True, True)     -- the index of words keeps the words of what was erased, in a copy too
    else do
      copied <- try (compactKhanaLocked h gen)
      case copied of
        Right ()                    -> pure (True, False)
        Left (e :: SomeException)
          | Just (_ :: SomeAsyncException) <- fromException e -> throwIO e     -- being stopped is not a reason to start a long job
          | otherwise                                         -> rebuildKhanaLocked h >> pure (True, True)
  pure (CleanReport (E.rwRewritten done) (E.rwSkipped done) (E.rwLeft done) cleaned rebuilt)

-- ---------------------------------------------------------------------------
-- Letting a quiet month go cold

data FreezeOptions = FreezeOptions
  { foMaxUnits :: Int          -- ^ freeze at most this many (kind × month) units in this call
  }

-- | As many units as there are.
defaultFreezeOptions :: FreezeOptions
defaultFreezeOptions = FreezeOptions { foMaxUnits = maxBound }

data FreezeReport = FreezeReport
  { frFrozen  :: [((Kind, Month), Maybe String)]   -- ^ each unit whose hot chunks were put into one cold chunk, and that chunk ('Nothing': nothing of them was left to keep)
  , frSkipped :: [(Kind, Month)]                    -- ^ units it gave up on because an erase changed them meanwhile; the next call finds them
  } deriving Show

-- | Put the units nobody has read or written for 'hcColdAfterMs' into cold chunks: the hot chunks of a unit become one,
-- with bigger blocks and no @mphf.idx@ (a smaller footprint, and a read that asks a block instead of a slot).  What
-- 'history' answers does not change, only where it is found.  A freeze reads through the erase records, so it also finishes
-- the Erase on those units.  Without 'hcColdAfterMs' nothing is ever cold, and this does nothing.
--
-- There is no scheduler and no thaw: call it when the host is quiet, as with 'clean'; a unit that is written again gets a hot
-- chunk, which the next freeze puts into a second cold chunk.  Call it without holding any lock of this Hosi.
freeze :: Hosi -> FreezeOptions -> IO FreezeReport
freeze h opts = do
  done <- E.freezeCold (hEvents h) (max 0 (foMaxUnits opts))
  pure (FreezeReport [ (E.fzUnit d, E.fzInto d) | d <- done, not (E.fzSkipped d), not (null (E.fzMerged d)) ]
                     [ E.fzUnit d | d <- done, E.fzSkipped d ])

-- ---------------------------------------------------------------------------
-- The carry (繰越)

data CarryOptions = CarryOptions
  { carThrough   :: Word64         -- ^ close the events up to this seq (no further than what is sealed: 'maxBound', the default, is "all that is sealed")
  , carBefore    :: Maybe Month    -- ^ only the months (creation months of the entities) before this one; 'Nothing' (the default): every month
  , carMaxMonths :: Int            -- ^ at most this many months in this call (the oldest first)
  , carKeep      :: [Keyword]      -- ^ attributes whose events all stay, whatever the cut (the primary key, and any @hosi.@ attribute, always do)
  }

-- | Every sealed event, every month, all at once, keeping only the primary key whole.
defaultCarryOptions :: CarryOptions
defaultCarryOptions = CarryOptions { carThrough = maxBound, carBefore = Nothing, carMaxMonths = maxBound, carKeep = [] }

data CarryReport = CarryReport
  { cyCarried :: [(Month, Int, Int)]   -- ^ each month that was written again: the events it had, and the events left
  , cyUntouched :: [Month]             -- ^ months read that had nothing to leave out (nothing was written)
  , cySkipped :: [Month]               -- ^ months it gave up on because an erase or a rewrite changed them meanwhile; the next call finds them
  , cyCut :: Word64                    -- ^ the cut it used
  } deriving Show

-- | The carry, as a bookkeeper closes a period: in each month, of the events up to the cut, keep only those that make
-- "now" at the cut (for each fact that holds, its last Create), and let the rest go from the disk: a Create and the
-- Delete that took it out again, a value that a newer one of a cardinality-one attribute replaced.  The ids, the seqs of
-- what is kept and every event after the cut stay as they are, so "now" is the same, today and after any later write,
-- and the khana is not touched ('Hosigraph.Internal.Fold.carryEvents' has why, and the tests check it).
--
-- What changes is the past: 'history' of an entity tells, for the time up to the cut, only what held at the cut.  An
-- 'EraseOwnedBy' finds an entity by the Creates its events still have, so a thing whose owner was changed, or taken out,
-- before the cut is no longer found by the old owner.  A backup taken before still has all of it.  The primary key keeps
-- all its events (what a public id names goes by the first one), and so does each attribute in 'carKeep'.
--
-- What "cardinality one" means is the schema this Hosi was opened with, the one the khana folds with.  A carry made under
-- one schema and a khana rebuilt later under another that gives an attribute cardinality many do not agree on the values
-- a newer one replaced: those are gone.
--
-- Each month is written again as at most two cold chunks (its Creates and its Deletes), read through the erase records
-- (so a carry also finishes an Erase there); a month that has nothing to leave out is not written.  The erased facts'
-- bytes in the khana's file are 'clean''s; the carry does not need it, as "now" did not change.  There is no scheduler:
-- call it when the host is quiet, without holding any lock of this Hosi.  While a live backfill runs it is refused,
-- as 'erase', 'clean' and 'freeze' are.
carry :: Hosi -> CarryOptions -> IO CarryReport
carry h opts = do
  mf <- E.manifestNow (hEvents h)
  let months = take (max 0 (carMaxMonths opts))
                 [ m | m <- S.toAscList (S.fromList (map ceMonth (mfChunks mf))), maybe True (m <) (carBefore opts) ]
      keepSet = S.fromList (carKeep opts ++ [ pkAttr pk | Just pk <- [hcPrimaryKey (hCfg h)] ])
      keep a = a `S.member` keepSet || "hosi." `T.isPrefixOf` kwText a
      folding evs cut = carryEvents (hSchema h) keep cut evs
  done <- mapM (E.carryMonth (hEvents h) folding (carThrough opts)) months
  pure CarryReport
    { cyCarried   = [ (E.cdMonth d, E.cdRead d, E.cdKept d) | d <- done, not (E.cdSkipped d), not (null (E.cdMerged d)) ]
    , cyUntouched = [ E.cdMonth d | d <- done, not (E.cdSkipped d), null (E.cdMerged d) ]
    , cySkipped   = [ E.cdMonth d | d <- done, E.cdSkipped d ]
    , cyCut       = maybe (carThrough opts) E.cdThrough (listToMaybe done) }

-- ---------------------------------------------------------------------------
-- Reading "now"

-- | Everything the khana knows about one entity: attribute -> values.
getEntity :: Hosi -> HosiId -> IO (M.Map Keyword [Value])
getEntity h i = do
  k <- readKhana h
  khanaEntity k i

-- | A Datalog query (EDN, Datalevin's) against "now".
query :: Hosi -> T.Text -> [Input] -> IO [[Value]]
query h txt inputs = do
  k <- readKhana h
  khanaQuery k txt inputs

-- | Like 'query', with @(pull ?e [...])@ allowed in @:find@.
queryCells :: Hosi -> T.Text -> [Input] -> IO [[Cell]]
queryCells h txt inputs = do
  k <- readKhana h
  khanaQueryCells k txt inputs

-- | The facts of one attribute from the high end of its order, as many as @n@: the entities with the largest value,
-- the largest value first and, among equal values, the largest id first.  For a timeline that is "the newest @n@" when
-- the attribute is a time (or an id that grows).
--
-- @highest h attr Nothing n@ gives the first @n@; @highest h attr (Just (v, e)) n@ gives the @n@ after the place
-- @(v, e)@ (the fact @(e, v)@ itself is not in the answer), so the cursor for the next page is the value and the id of
-- the last fact of this one.  Ask for the entities of the answer with 'getEntities'.
--
-- This directly walks the attribute's index from its end and reads about @n@ facts without asking the
-- query planner to choose a scan. It is a
-- walk and not a search: it cannot be given a filter (not a month); for the facts of some keys (the followed) see
-- 'highestIn'; for any other, ask for more than you need and filter, or use a query over a window.
--
-- The attribute has to be in the schema with a type (@TLong@, @TString@, ...: an attribute with no type is kept in an order
-- that is of no use), and not be a 'tuple'; the cursor's value has the attribute's type.  A refused call is a
-- 'BadArgument'.  The order is Datalevin's for that type: numbers by size, strings by their bytes.
highest :: Hosi -> Keyword -> Maybe (Value, HosiId) -> Int -> IO [Datom]
highest h a cur n = do
  when (n < 1) $ throwIO (BadArgument ("highest: the count is " ++ show n ++ ", and has to be 1 or more"))
  case M.lookup a (hSchema h) of
    Nothing -> throwIO (BadArgument ("highest: " ++ show a ++ " is not in the schema, and an attribute with no type has no order to walk"))
    Just s
      | not (null (asTuple s)) -> throwIO (BadArgument ("highest: " ++ show a ++ " is a tuple, and the order of a tuple was not tried"))
      | asType s == TAny       -> throwIO (BadArgument ("highest: " ++ show a ++ " has no type (TAny): Datalevin keeps it in an order that is of no use; give it one"))
      | Just (v, _) <- cur, not (fits (asType s) v) ->
          throwIO (BadArgument ("highest: the cursor's value " ++ T.unpack (renderValue v) ++ " is not a " ++ show (asType s) ++ ", which is what " ++ show a ++ " holds"))
      | otherwise -> pure ()
  k <- readKhana h
  khanaHighest k a cur n
  where fits = valueFits

-- | Whether a value is of the type an attribute declares.
valueFits :: ValueType -> Value -> Bool
valueFits t v = case (t, v) of
  (TString, VStr _) -> True; (TLong, VInt _) -> True; (TRef, VInt _) -> True
  (TDouble, VDouble _) -> True; (TBool, VBool _) -> True; (TKeyword, VKw _) -> True; (TUuid, VUuid _ _) -> True
  _ -> False

-- | Like 'highest', for the facts of some keys only: "the newest @n@ of the notes of these authors".
--
-- The attribute is a two-part 'tuple', @(key, order)@, of attributes of one entity: say @tuple ["note/by", "note/at"]@
-- under the name @"note/by+at"@, and @highestIn h "note/by+at" authors Nothing 20@.  The answer is the facts of that tuple attribute whose key is one of
-- @keys@: at most @n@, the largest order value first and, among equal values, the largest id first, whichever key they are
-- under; the value of a fact is @VTuple [Just key, Just order]@.  The cursor is the same as @highest@'s: @Just (order, id)@
-- of the last fact of the page before (the order value, not the tuple).
--
-- What it costs is about one seek in the index per key plus one per fact in the answer, and does not depend on how the
-- facts are spread among the keys.  Walking 'highest' and dropping the facts whose key is not wanted costs a read for every
-- fact newer than the last one that passes: nothing when the keys are busy, the whole attribute when they are quiet
-- (that walk, measured in Datalevin alone: 0.7 ms against 900 ms, 200k facts, 400 keys).  Through hosigraph with the
-- JVM khana, 400 keys that have 400 facts each: 3.9 ms, against 240 ms for the same question as an @:order-by … :limit@
-- query; there is a floor of 2 to 6 ms for every call, so with few keys that wrote little the query does as well (the
-- guide has the table).  A key that has no facts, and a key given twice, are harmless.  The keys are not limited in
-- number, but the cost is per key, so a very long list is a long call.
--
-- The tuple has to have exactly two parts, both in the schema with a type; the order part has to be
-- a @TLong@ (the walk of a key starts at the largest long); each key has the key part's type; the cursor's value is a
-- long.  The tuple may be not unique: the facts of one key that tie in the order value are told apart by the id.  A refused
-- call is a 'BadArgument'.  For a filter that is not "the key is one of these", ask for more than you need and drop what
-- fails (what the first rows of the answer lack is not lost: the cursor goes on from them).
highestIn :: Hosi -> Keyword -> [Value] -> Maybe (Value, HosiId) -> Int -> IO [Datom]
highestIn h a keys cur n = do
  when (n < 1) $ refuse ("the count is " ++ show n ++ ", and has to be 1 or more")
  case M.lookup a (hSchema h) of
    Nothing -> refuse (show a ++ " is not in the schema")
    Just s -> case asTuple s of
      [kp, op] -> do
        ks <- part kp
        os <- part op
        when (asType os /= TLong) $
          refuse (show op ++ " is the order part of " ++ show a ++ " and has to be a TLong (it is " ++ show (asType os) ++ "): the walk of a key starts at the largest long")
        case [ v | v <- keys, not (valueFits (asType ks) v) ] of
          v : _ -> refuse ("the key " ++ T.unpack (renderValue v) ++ " is not a " ++ show (asType ks) ++ ", which is what " ++ show kp ++ " holds")
          []    -> pure ()
        case cur of
          Just (v, _) | not (valueFits TLong v) ->
            refuse ("the cursor's value " ++ T.unpack (renderValue v) ++ " is not a TLong, which is what " ++ show op ++ " holds")
          _ -> pure ()
      _ -> refuse (show a ++ " is not a tuple of two attributes, (key, order)")
  k <- readKhana h
  khanaHighestIn k a keys cur n
  where
    refuse msg = throwIO (BadArgument ("highestIn: " ++ msg))
    part p = case M.lookup p (hSchema h) of
      Nothing -> refuse (show p ++ ", a part of " ++ show a ++ ", is not in the schema")
      Just ps
        | asType ps == TAny -> refuse (show p ++ ", a part of " ++ show a ++ ", has no type (TAny): Datalevin keeps it in an order that is of no use")
        | otherwise         -> pure ps

-- | The attribute to walk, or a derived @(key, order)@ tuple and the selected keys.
-- For 'ByKeys' the order component must be a long.
data IndexSource
  = ByAttribute Keyword
  | ByKeys Keyword [Value]
  deriving (Eq, Show)

-- | An exclusive position in decreasing order of value, then entity id.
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
          entries = map entry shown
          next = if null more then Nothing
                 else (\e -> IndexCursor (entryValue e) (entryId e)) <$> listToMaybe (reverse entries)
      pure (IndexPage entries next)
  where
    entry d = case source of
      ByAttribute _ -> IndexEntry (dE d) (dV d) Nothing
      ByKeys _ _ -> case dV d of
        VTuple [Just key, Just order] -> IndexEntry (dE d) order (Just key)
        _ -> IndexEntry (dE d) (dV d) Nothing

-- | Resolve values of a unique attribute to internal ids, in the order asked ('Nothing' where no entity
-- has the value).  This is the small translation point between a host-owned name and the id the events use.
lookupIds :: Hosi -> Keyword -> [Value] -> IO [Maybe HosiId]
lookupIds h a vs = do
  case M.lookup a (hSchema h) of
    Nothing -> throwIO (BadArgument ("lookupIds: " ++ show a ++ " is not a unique attribute of the schema"))
    Just s
      | asUnique s == NotUnique -> throwIO (BadArgument ("lookupIds: " ++ show a ++ " is not unique"))
      | otherwise -> case [ v | v <- vs, asType s /= TAny, not (valueFits (asType s) v) ] of
          v : _ -> throwIO (BadArgument ("lookupIds: " ++ show a ++ " holds " ++ show (asType s) ++ ", and " ++ T.unpack (renderValue v) ++ " is not one"))
          []    -> pure ()
  found <- case hcPrimaryKey (hCfg h) of
    Just pk | pkAttr pk == a -> lookupPrimaryValuesPublic h a vs
    _ -> do
      conn <- readKhana h
      lookupValuesCached h conn a vs
  pure [ M.lookup v found | v <- vs ]

-- | Resolve public primary ids to internal ids.  'BadArgument' when this Hosi has no 'hcPrimaryKey'.
lookupPrimaryIds :: Hosi -> [Value] -> IO [Maybe HosiId]
lookupPrimaryIds h vs = case hcPrimaryKey (hCfg h) of
  Nothing -> throwIO (BadArgument "lookupPrimaryIds: this Hosi has no primary key (hcPrimaryKey)")
  Just pk -> lookupIds h (pkAttr pk) vs

-- | Read entities named by values of a unique attribute.  The answer is in the order asked, with 'Nothing'
-- where the value names no entity; unlike 'getEntities', an empty entity and a missing name are not the same.
getEntitiesBy :: Hosi -> Keyword -> [Value] -> IO [Maybe (M.Map Keyword [Value])]
getEntitiesBy h a vs = do
  resolved <- lookupIds h a vs
  let present = catMaybes resolved
  entities <- getEntities h present
  let byId = M.fromList (zip present entities)
  pure [ i >>= (`M.lookup` byId) | i <- resolved ]

-- | Read entities by their public primary ids.  'BadArgument' when this Hosi has no 'hcPrimaryKey'.
getEntitiesByPrimaryId :: Hosi -> [Value] -> IO [Maybe (M.Map Keyword [Value])]
getEntitiesByPrimaryId h vs = case hcPrimaryKey (hCfg h) of
  Nothing -> throwIO (BadArgument "getEntitiesByPrimaryId: this Hosi has no primary key (hcPrimaryKey)")
  Just pk -> getEntitiesBy h (pkAttr pk) vs

-- | Many entities, all from the same instant.  The answers are in the order asked.  With a Datalevin
-- khana this is one round trip instead of one per entity.
getEntities :: Hosi -> [HosiId] -> IO [M.Map Keyword [Value]]
getEntities h is = do
  k <- readKhana h
  khanaEntities k is

-- | Many queries, all against the same instant, answers in the order asked.  With a Datalevin khana
-- this is one round trip instead of one per query.  If one of them fails, the call fails (and nothing
-- is returned).
queryMany :: Hosi -> [(T.Text, [Input])] -> IO [[[Value]]]
queryMany h qs = do
  k <- readKhana h
  khanaQueryMany k qs

-- | Like 'queryMany', with @(pull ?e [...])@ allowed in @:find@.
queryCellsMany :: Hosi -> [(T.Text, [Input])] -> IO [[[Cell]]]
queryCellsMany h qs = do
  k <- readKhana h
  khanaQueryCellsMany k qs

-- ---------------------------------------------------------------------------
-- Reading the past

-- | Every event about one entity (Creates and Deletes, oldest first).
history :: Hosi -> HosiId -> IO [Event]
history = E.history . hEvents

-- | Like 'history', plus what the lookup did (which chunks were skipped by the zone map,
-- which were asked 「星かな？」 and what they answered).
historyTrace :: Hosi -> HosiId -> IO ([Event], LookupTrace)
historyTrace = E.historyTrace . hEvents

-- ---------------------------------------------------------------------------
-- Keeping it honest

-- | Throw the khana away and fold it again from chunks and tail.  Same answers, by design.
rebuildKhana :: Hosi -> IO ()
rebuildKhana h = E.withEventsLock (hEvents h) (rebuildKhanaLocked h)

-- | 'rebuildKhana' for a caller that holds the events lock.
rebuildKhanaLocked :: Hosi -> IO ()
rebuildKhanaLocked h = do
  let fresh = freshDir h
  removePathForcibly fresh
  (newConn, refused) <- buildKhana h fresh
  closeKhana newConn
  if null refused
    then installFreshKhana h fresh
    else do
      -- The schema is the one this khana has been folded under since open, so a batch it takes now is one it took
      -- when it was written.  If it refuses an acknowledged batch anyway, something is wrong, and an acknowledged
      -- write is not ours to cut.  But a batch kept after a lost reply was never acknowledged: if it still refuses
      -- now, it was never the caller's fact, so it is cut from the log rather than kept as corruption.
      uncertain <- readIORef (hUncertainSeqs h)
      let refusedSeqs = S.fromList [ evSeq e | b <- refused, e <- b ]
      if S.isSubsetOf refusedSeqs uncertain && not (S.null refusedSeqs)
        then do
          -- Every refused batch was kept after a lost reply, so none of it was acknowledged and the
          -- fresh khana (which did not fold it) is the consistent one.  Cut those batches out of the
          -- tail and install the fresh khana; a may-have-committed fact that the khana itself refused
          -- is not one we can both keep and keep replaying.
          batches <- E.tailBatches ev
          -- drop the cached primary ids before the cut: an interruption after it would leave the tail
          -- already shortened but the cache still holding ids for entities that were never written
          clearPrimaryIds h
          E.resetTailTo ev [ b | b <- batches, b `notElem` refused ]
          writeIORef (hUncertainSeqs h) (S.difference uncertain refusedSeqs)
          installFreshKhana h fresh
        else do
          removePathForcibly fresh
          throwIO (Corrupt ("the khana refuses " ++ show (length refused) ++ " logged batch(es) that were acknowledged; "
                            ++ "the log was not cut and the khana is as it was"))
  where ev = hEvents h

-- | Make the khana a compacted copy of itself, stamped as clean at erase number @gen@.  For a caller that holds the events
-- lock (so nothing is written to the khana meanwhile).  The copy is made in the 'freshDir', opened to be stamped and to be
-- compared with the live khana (same folded seq, same number of facts), and only then takes the live one's place; a copy
-- that is not made, or does not agree, is thrown away and the exception goes up, with the live khana as it was.
compactKhanaLocked :: Hosi -> Int -> IO ()
compactKhanaLocked h gen = do
  let fresh = freshDir h
  live <- readIORef (hKhana h)
  removePathForcibly fresh
  (do khanaCompactTo live fresh
      new <- openKhana (hRuntime h) (hcKhanaBackend (hCfg h)) fresh (hSchema h)
      (do setCleanGen new gen
          a <- khanaFoldedAndCount live
          b <- khanaFoldedAndCount new
          when (a /= b) $ throwIO (Corrupt ("the compacted khana does not agree with the live one: " ++ show b ++ " against " ++ show a)))
        `finally` closeKhana new) `onException` removePathForcibly fresh
  installFreshKhana h fresh

-- | Put the khana built in @fresh@ in the live one's place: let go of the live khana, move the directory, open it.
-- (The same steps whether the new file was folded from the events or copied.)
--
-- If the move or the open fails (on Windows a file still open somewhere refuses both), the live khana is already
-- closed: whatever is at the live place then (the old khana if it was not removed, else nothing, which opens empty)
-- is opened again, and recovery is marked, so the next call checks it against the log and makes it again if it must.
-- The error still goes up.
installFreshKhana :: Hosi -> FilePath -> IO ()
installFreshKhana h fresh = do
  old <- readIORef (hKhana h)
  closeKhana old
  conn <- (placeFreshKhana h fresh >> open) `onException` reopenLive
  writeIORef (hKhana h) conn
  writeIORef (hNeedsRecovery h) False
  writeIORef (hUncertainSeqs h) S.empty
  where
    open = openKhana (hRuntime h) (hcKhanaBackend (hCfg h)) (khanaDir h) (hSchema h)
    reopenLive = do
      writeIORef (hNeedsRecovery h) True
      r <- try open
      case r of
        Right conn             -> writeIORef (hKhana h) conn
        Left (_ :: SomeException) -> pure ()   -- the next call's recovery makes it again from the events

-- | Move the khana built in @fresh@ to the live place, over whatever is there.  Nothing may have the old one open.  (A crash
-- between the removal and the move leaves no khana, and the next open makes one from the events.)
placeFreshKhana :: Hosi -> FilePath -> IO ()
placeFreshKhana h fresh = do
  removePathForcibly (khanaDir h)
  renameDirectory fresh (khanaDir h)
  syncDir (hDir h)

-- ---------------------------------------------------------------------------
-- Backfill: read the events newest first, up to a month

-- | What a backfill can say at one step.  A chunk is made for one /creation/ month, and the updates and deletes of an
-- entity go to the chunks of the month it was created in.  So when every chunk of a month has been read, every entity
-- created in that month is whole, and a question about those entities is answered as the finished khana would.
data Coverage = Coverage
  { cvSince    :: Month
  , cvComplete :: [Month]   -- ^ months with every chunk read (and the log): their entities are whole
  , cvPending  :: [Month]   -- ^ months with chunks still unread: an entity there may be missing, or be held with only its newer facts
  } deriving (Eq, Show)

-- | Nothing is pending: every entity created since 'cvSince' is whole, and the khana answers about them as a full one would
-- (a reference to an entity created before 'cvSince' points at nothing).
cvQueryable :: Coverage -> Bool
cvQueryable = null . cvPending

-- | One step of 'backfillSince', as the callback sees it.
data BackfillStage = BackfillStage
  { bfIndex      :: Int        -- ^ from 0: the unsealed log comes first, then the sealed events from the newest to the oldest
  , bfCount      :: Int        -- ^ how many steps there are
  , bfEventsRead :: Int        -- ^ events read so far
  , bfFactsHeld  :: Int        -- ^ facts in the khana (an update whose Create is not read yet is one of them)
  , bfCoverage   :: Coverage
  } deriving Show

-- | Read the events newest first, only those of entities created in @since@ or after, into a new khana in @dir@
-- (which must not exist), and tell after every step what can be asked.  The callback gets the khana as it is then
-- (read it with 'khanaEntity' or 'khanaQuery' from "Hosigraph.Internal.Khana"): an update whose Create has not been read is
-- held as it is, so the entity shows with the facts known so far.  When the last step is done, the khana holds what
-- a full one holds for those entities (a test checks this, for any step sizes).  The open khana and the last
-- 'Coverage' are returned; the caller closes it.
--
-- This khana is on its own: it is not the one 'getEntity' reads, and it carries neither the folded seq nor the schema
-- mark, so an open never takes it for a whole one.  The events lock is held for the whole reading, so the callback must
-- not write to this 'Hosi', and writes wait.  If anything fails, the khana is closed and @dir@ is removed.
backfillSince :: Hosi -> FilePath -> Month -> (BackfillStage -> Khana -> IO ()) -> IO (Khana, Coverage)
backfillSince h dir since each = do
  exists <- doesPathExist dir
  -- compared as the file system resolves them (absolute, symbolic links followed), so a relative path or an alias is caught too
  target <- canonicalizePath dir
  taken <- mapM canonicalizePath [khanaDir h, freshDir h]
  inLive <- inLiveRoot h target
  when (exists || target `elem` taken || inLive) $
    throwIO (BadArgument "backfillSince: give it a directory that does not exist yet (a backfilled khana is not the live one)")
  E.withEventsLock (hEvents h) $ do
    ensureKhanaLocked h
    conn <- openKhana (hRuntime h) (hcKhanaBackend (hCfg h)) dir (hSchema h)
    (do st <- newIORef (emptyBack, 0 :: Int, 0 :: Int, Coverage since [] [])
        E.eventsBackEach (hEvents h) since $ \bs -> do
          (b, nEv, nFacts, _) <- readIORef st
          forM_ (backOrder b (E.bsEvents bs)) $ \why -> throwIO (Corrupt ("backfillSince: " ++ why))
          let (facts, b') = backStep (hSchema h) b (E.bsEvents bs)
              cov = Coverage since [ m | (m, 0) <- M.toAscList (E.bsLeft bs) ] [ m | (m, n) <- M.toAscList (E.bsLeft bs), n > 0 ]
              nEv' = nEv + length (E.bsEvents bs)
              nFacts' = nFacts + length facts
          applyFacts 2000 (forReplay (hcLegacyReplay (hCfg h)) conn) facts
          writeIORef st (b', nEv', nFacts', cov)
          each (BackfillStage (E.bsIndex bs) (E.bsCount bs) nEv' nFacts' cov) conn
        (_, _, _, cov) <- readIORef st
        pure (conn, cov))
      `onException` (closeKhana conn >> removePathForcibly dir)

-- | Check everything checkable: the manifest's signature, every chunk file's hash and
-- footer, every MPHF (each id finds exactly its own events), and that the live khana
-- equals a khana freshly folded from the events.  Empty list = all good.
verify :: Hosi -> IO [String]
verify h = E.withEventsLock (hEvents h) $ do
  ensureKhanaLocked h
  (manifestOk, p1) <- E.verifyEvents (hEvents h)
  if not manifestOk then pure p1 else (p1 ++) <$> khanaCheck
  where
    khanaCheck = do
      let fresh = verifyDir h
      removePathForcibly fresh
      r <- try (buildKhana h fresh)
      case r of
        Left (e :: SomeException) -> removePathForcibly fresh >> pure ["khana: cannot rebuild: " ++ show e]
        Right (c2, _) -> do
          live <- readIORef (hKhana h)
          -- page by page: what is held is a page of each khana, not the khanas (527,971 facts took 4.3GB held whole)
          r2 <- try (compareKhanas verifyPage live c2)
          closeKhana c2
          removePathForcibly fresh
          case r2 of
            Left (e :: SomeException) -> pure ["khana: cannot compare: " ++ show e]
            Right (extra, missing) ->
              pure [ "khana differs from a fresh fold: " ++ show extra ++ " extra, " ++ show missing ++ " missing" | extra + missing > 0 ]
    -- facts per page.  Real data, 527,971 facts, dtlv: 10,000 -> hosigraph 157MB, 65 s; a page of 50,000 held 605MB.  The smaller one: this is rare work, and a box may be small.
    verifyPage = 10000 :: Int

data Stats = Stats
  { stGeneration  :: Int
  , stChunks      :: Int
  , stSealedSeq   :: Word64
  , stNextSeq     :: Word64
  , stTailEvents  :: Int
  , stTailBytes   :: Integer
  , stFoldedSeq   :: Word64
  , stKhanaDatoms :: Word64
  } deriving Show

stats :: Hosi -> IO Stats
stats h = do
  conn <- readKhana h
  es <- E.eventsStats (hEvents h)
  (fs, n) <- khanaFoldedAndCount conn
  pure (Stats (xsGeneration es) (xsChunks es) (xsSealedSeq es) (xsNextSeq es) (xsTailEvents es) (xsTailBytes es) fs n)

-- ---------------------------------------------------------------------------
-- Live backfill: read the past newest first while writes go on, and swap it in when it is whole

-- | A backfill that is read one step at a time ('liveBackfillStep'), with the events lock let go of between the steps,
-- so writes go on meanwhile.  Every write that commits is folded into it as well (forward: it is newer than everything
-- the backfill will read), and settles what it touches ('backForward'), so no older event read later overrides it.
--
-- So at every moment its khana holds, about the entities created in its month or after, a part of what the world's
-- khana holds /now/ (never something else), and when every step is read it holds all of it.  When it covers the whole
-- world (no event of an older month was left out) it can take the world khana's place ('swapInBackfill').
--
-- It lives in a directory of its own in the world's ('liveBackfillDir', under 'liveBackfillRoot') and not beyond its 'Hosi': closing the 'Hosi' lets it go, and
-- the next open removes what is left.  One at a time for each 'Hosi'.  While it runs, the chunks it planned are held
-- ('E.holdChunks'): 'erase', 'clean' and 'freeze' are refused ('BadArgument').
data LiveBackfill = LiveBackfill
  { lbHosi  :: Hosi
  , lbDir   :: FilePath               -- ^ this run's own directory: a snapshot of a run that is over cannot meet the next run's khana
  , lbKhana :: Khana
  , lbSince :: Month
  , lbState :: IORef LiveState
  }

data LiveState = LiveState
  { lsBack     :: !Back
  , lsTail     :: Maybe [Event]       -- ^ the unsealed events of the plan, until step 0 has read them
  , lsGroups   :: [[ChunkEntry]]      -- ^ the sealed groups still to read, the newest first
  , lsLeft     :: M.Map Month Int     -- ^ chunks still unread, by month
  , lsNext     :: !Int                -- ^ the index of the next step
  , lsCount    :: !Int
  , lsEvents   :: !Int                -- ^ events read from the past (the writes folded in are not counted)
  , lsFacts    :: !Int                -- ^ facts in the khana after the last step (what the reading put in, and the writes folded in)
  , lsMirrored :: !Word64             -- ^ every event up to this seq is in the khana, or in the part of the plan still to read
  , lsOutside  :: !Bool               -- ^ an event of an entity created before the month was left out: this khana is not the world's
  , lsBroken   :: Maybe String        -- ^ folding a write into it failed: it can be read, but it is not taken any further
  , lsOpen     :: !Bool               -- ^ False once it was swapped in or let go of
  }

-- | Where a live backfill builds its khana: beside the world's own, so that swapping it in is a rename.
liveBackfillDir :: LiveBackfill -> FilePath
liveBackfillDir = lbDir

-- | Where the live backfills of a world are made, each in a directory of its own.  It holds a mark ('liveMark') that says
-- hosigraph made it: open removes it only then, so a directory of the same name that somebody else made is left alone.
liveBackfillRoot :: Hosi -> FilePath
liveBackfillRoot h = liveRootOf (hDir h)

liveRootOf :: FilePath -> FilePath
liveRootOf dir = dir </> "live-backfill"

liveMark :: FilePath -> FilePath
liveMark root = root </> "made-by-hosigraph-live-backfill"

-- | Remove what a live backfill left (one runs no longer than its 'Hosi'), if hosigraph made it.
clearLiveRoot :: FilePath -> IO ()
clearLiveRoot dir = do
  let root = liveRootOf dir
  ours <- doesFileExist (liveMark root)
  when ours (removePathForcibly root)

-- | Whether a path is in the place of the live backfills (then 'backfillSince' refuses it).
inLiveRoot :: Hosi -> FilePath -> IO Bool
inLiveRoot h p = do
  root <- addTrailingPathSeparator <$> canonicalizePath (liveBackfillRoot h)
  p' <- addTrailingPathSeparator <$> canonicalizePath p
  pure (root `isPrefixOf` p')

-- | Start a live backfill of the entities created in @since@ or after.  Nothing is read yet: step 0 (the unsealed log)
-- is the first 'liveBackfillStep'.  What is to be read is fixed now, under the lock (the log as it is, and the chunks
-- of the manifest as it is); what is written after is folded in by the writes.  'BadArgument' when one is under way.
-- A cancel that comes after it has started, before the handle is back, leaves it under way: 'abandonLiveBackfillOf' lets it go.
startLiveBackfill :: Hosi -> Month -> IO LiveBackfill
startLiveBackfill h since = E.withEventsLock (hEvents h) $ do
  running <- readIORef (hLive h)
  forM_ running $ \_ -> throwIO (BadArgument "startLiveBackfill: a live backfill is under way already; swap it in or let it go first")
  ensureKhanaLocked h
  let root = liveBackfillRoot h
  run <- hashUnique <$> newUnique
  let dir = root </> ("run-" ++ show run)
  -- a root that is there without the mark is not ours: it is not touched, and no backfill starts
  rootThere <- doesPathExist root
  marked <- doesFileExist (liveMark root)
  when (rootThere && not marked) $
    throwIO (BadArgument ("startLiveBackfill: " ++ show root ++ " is there and hosigraph did not make it; move it away first.  Nothing was touched"))
  createDirectoryIfMissing True root
  writeFile (liveMark root) "made by hosigraph for a live backfill; removed when the world is opened\n"
  -- masked: the khana is opened with its cleanup in place before anything else may be interrupted, and the hold and the
  -- registration are taken together, after the last thing that can fail, so an exception (a cancel too) either leaves
  -- neither taken, or comes after both, when the backfill is the caller's to let go of
  mask $ \restore -> do
    conn <- openKhana (hRuntime h) (hcKhanaBackend (hCfg h)) dir (hSchema h) `onException` removePathForcibly dir
    lb <- restore (do
      plan <- E.backPlan (hEvents h) since
      st <- newIORef LiveState
        { lsBack = emptyBack, lsTail = Just (E.bpTail plan), lsGroups = E.bpGroups plan, lsLeft = E.bpLeft plan
        , lsNext = 0, lsCount = 1 + length (E.bpGroups plan), lsEvents = 0, lsFacts = 0
        , lsMirrored = E.bpLastSeq plan, lsOutside = E.bpOutside plan, lsBroken = Nothing, lsOpen = True }
      pure (LiveBackfill h dir conn since st)) `onException` (closeKhana conn >> removePathForcibly dir)
    E.holdChunks (hEvents h)            -- neither can be interrupted: no exception comes between them
    writeIORef (hLive h) (Just lb)
    pure lb

-- | The khana of a live backfill, to read ('khanaEntity', 'khanaQuery', ... of "Hosigraph.Internal.Khana").  It is closed
-- when the backfill is swapped in or let go of.
liveBackfillKhana :: LiveBackfill -> Khana
liveBackfillKhana = lbKhana

-- | Read the next step (the log first, then the sealed groups from the newest to the oldest), with the events lock held
-- for that step only.  'Nothing' when every step has been read.
liveBackfillStep :: LiveBackfill -> IO (Maybe BackfillStage)
liveBackfillStep lb = E.withEventsLock (hEvents h) $ do
  usable lb "liveBackfillStep"
  ensureKhanaLocked h
  mirrorLive h
  usable lb "liveBackfillStep"
  st <- readIORef (lbState lb)
  next <- case (lsTail st, lsGroups st) of
    (Just evs, _)    -> pure (Just (evs, st { lsTail = Nothing }))
    (Nothing, g : gs) -> do
      evs <- E.readBackGroup (hEvents h) g
      pure (Just (evs, st { lsGroups = gs, lsLeft = foldl (\m c -> M.adjust (subtract 1) (ceMonth c) m) (lsLeft st) g }))
    (Nothing, [])    -> pure Nothing
  case next of
    Nothing -> pure Nothing
    Just (evs, st1) -> do
      forM_ (backOrder (lsBack st1) evs) $ \why -> throwIO (Corrupt ("liveBackfillStep: " ++ why))
      let (facts, b') = backStep (hSchema h) (lsBack st1) evs
      applyFacts 2000 (forReplay (hcLegacyReplay (hCfg h)) (lbKhana lb)) facts
      -- the facts held are counted in the khana: the writes folded in since put facts in, and took some out
      (_, held) <- khanaFoldedAndCount (lbKhana lb)
      let st2 = st1 { lsBack = b', lsNext = lsNext st1 + 1, lsEvents = lsEvents st1 + length evs, lsFacts = fromIntegral held }
      writeIORef (lbState lb) st2
      pure (Just (stageOf lb st2))
  where h = lbHosi lb

stageOf :: LiveBackfill -> LiveState -> BackfillStage
stageOf lb st = BackfillStage (lsNext st - 1) (lsCount st) (lsEvents st) (lsFacts st) (coverageOf lb st)

coverageOf :: LiveBackfill -> LiveState -> Coverage
coverageOf lb st = Coverage (lbSince lb) [ m | (m, n) <- M.toAscList left, n == 0 ] [ m | (m, n) <- M.toAscList left, n > 0 ]
  where
    -- before step 0 is read, every month of the plan is still pending, the months of the log alone too
    left = if isJust (lsTail st) then M.map (max 1) (lsLeft st) else lsLeft st

-- | What can be asked of it now (as 'bfCoverage' says after a step).
liveBackfillCoverage :: LiveBackfill -> IO Coverage
liveBackfillCoverage lb = coverageOf lb <$> readIORef (lbState lb)

-- | Every step has been read, and nothing was left out (no event of an entity created before its month, in the past or
-- written since): its khana is the world's khana, and 'swapInBackfill' may put it in place.
liveBackfillWhole :: LiveBackfill -> IO Bool
liveBackfillWhole lb = do
  st <- readIORef (lbState lb)
  pure (lsOpen st && isNothing (lsBroken st) && isNothing (lsTail st) && null (lsGroups st) && not (lsOutside st))

-- | Put a whole live backfill ('liveBackfillWhole') in the place of the world's khana, under the events lock: it is
-- stamped as a khana folded from the events is (the folded seq, the erase number, the schema mark), checked against
-- the live khana (the same number of facts), and moved into place; the old khana goes.  'BadArgument' when it is not
-- whole (the backfill is left as it was); 'Corrupt' when the count differs (then it is let go of, and the world's khana
-- is as it was).
swapInBackfill :: LiveBackfill -> IO ()
swapInBackfill lb = E.withEventsLock (hEvents h) $ do
  usable lb "swapInBackfill"
  ensureKhanaLocked h
  mirrorLive h
  whole <- liveBackfillWhole lb
  st <- readIORef (lbState lb)
  unless whole $ throwIO (BadArgument ("swapInBackfill: the backfill is not whole: " ++
    if lsOutside st then "it left out the entities created before " ++ showMonth (lbSince lb) ++ ", so it can never be the world's khana"
    else show (length (lsGroups st) + maybe 0 (const 1) (lsTail st)) ++ " step(s) are still to be read"))
  let conn = lbKhana lb
  (do lastS <- E.lastSeq (hEvents h)
      gen <- E.eraseGeneration (hEvents h)
      setFoldedSeq conn lastS
      when (gen > 0) (setEraseGen conn gen)              -- the erased ids were never read, and nothing was erased since it began
      setSchemaMark conn (hSchema h)
      live <- readIORef (hKhana h)
      (_, a) <- khanaFoldedAndCount live
      (_, b) <- khanaFoldedAndCount conn
      when (a /= b) $ throwIO (Corrupt ("swapInBackfill: the backfill holds " ++ show b ++ " facts and the world's khana " ++ show a
                                        ++ "; the world's khana was left as it was"))) `onException` letGo lb
  closeKhana conn
  finish lb
  installFreshKhana h (lbDir lb)
  removePathForcibly (liveBackfillRoot h)
  where h = lbHosi lb

-- | Stop a live backfill and remove its khana.  Nothing happens to the world.  (Doing it twice is no harm.)
abandonLiveBackfill :: LiveBackfill -> IO ()
abandonLiveBackfill lb = E.withEventsLock (hEvents (lbHosi lb)) (letGo lb)

-- | Let go of whatever live backfill this 'Hosi' has under way, if any: for a caller that has no handle to it (a
-- 'startLiveBackfill' that was cancelled after it had started, but before its handle came back).  Nothing happens to the world.
abandonLiveBackfillOf :: Hosi -> IO ()
abandonLiveBackfillOf h = E.withEventsLock (hEvents h) (readIORef (hLive h) >>= mapM_ letGo)

-- | 'abandonLiveBackfill' for a caller that holds the events lock.
letGo :: LiveBackfill -> IO ()
letGo lb = do
  st <- readIORef (lbState lb)
  when (lsOpen st) $ do
    (closeKhana (lbKhana lb) `catch` \(_ :: SomeException) -> pure ()) `finally` finish lb
    removePathForcibly (liveBackfillRoot (lbHosi lb))      -- one runs at a time: what is there is this one's

-- | It is not under way any more: the chunks are let go of, and writes are not folded into it.
finish :: LiveBackfill -> IO ()
finish lb = uninterruptibleMask_ $ do             -- all three or none: 'letGo' skips a backfill that is no longer open
  modifyIORef' (lbState lb) (\st -> st { lsOpen = False })
  E.releaseChunks (hEvents (lbHosi lb))
  writeIORef (hLive (lbHosi lb)) Nothing

usable :: LiveBackfill -> String -> IO ()
usable lb what = do
  st <- readIORef (lbState lb)
  unless (lsOpen st) $ throwIO (BadArgument (what ++ ": this live backfill was swapped in or let go of"))
  forM_ (lsBroken st) $ \why -> throwIO (Corrupt (what ++ ": a write could not be folded into the live backfill (" ++ why
                                                  ++ "); let it go (abandonLiveBackfill) and start again"))

-- | Fold into the live backfill, if there is one, every event after the last one it has: the writes that committed
-- since.  For a caller that holds the events lock, with the khana agreeing with the log (no batch kept after a lost
-- reply waits: such a batch may still be cut, and is folded only once it is settled).  A failure here does not fail
-- the write that came before it (that is committed): it marks the backfill broken.
mirrorLive :: Hosi -> IO ()
mirrorLive h = readIORef (hLive h) >>= mapM_ go
  where
    ev = hEvents h
    go lb = do
      st <- readIORef (lbState lb)
      pending <- readIORef (hNeedsRecovery h)
      uncertain <- readIORef (hUncertainSeqs h)
      lastS <- E.lastSeq ev
      when (lsOpen st && isNothing (lsBroken st) && not pending && S.null uncertain && lastS > lsMirrored st) $ do
        r <- try $ do
          sealedRef <- newIORef []
          E.eventsAfterEach ev (lsMirrored st) (\g -> modifyIORef' sealedRef (++ g))
          sealed <- readIORef sealedRef
          batches <- E.tailBatches ev
          let evs = sealed ++ [ e | b <- batches, e <- b, evSeq e > lsMirrored st, evSeq e > maxSeqOf sealed ]
              (inside, outside) = partition (\e -> idMonth (evId e) >= lbSince lb) evs
          applyForward (forReplay (hcLegacyReplay (hCfg h)) (lbKhana lb)) inside
          pure (backForward (hSchema h) (lsBack st) inside, nub (map (idMonth . evId) inside), not (null outside))
        case r of
          -- a month that only the writes brought (a new entity of this month, say) has no chunk to read: its entities are whole
          Right (b', months, out) -> writeIORef (lbState lb) st { lsBack = b', lsMirrored = lastS, lsOutside = lsOutside st || out
                                                                , lsLeft = M.unionWith (+) (lsLeft st) (M.fromList [ (m, 0) | m <- months ]) }
          Left (e :: SomeException)
            | Just (_ :: SomeAsyncException) <- fromException e -> throwIO e
            | otherwise -> writeIORef (lbState lb) st { lsBroken = Just (displayException e) }
    maxSeqOf = foldl (\m e -> max m (evSeq e)) 0
