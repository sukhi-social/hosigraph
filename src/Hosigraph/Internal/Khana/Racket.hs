-- SPDX-License-Identifier: BlueOak-1.0.0
{-# LANGUAGE CPP, OverloadedStrings, ScopedTypeVariables #-}
-- |
-- Module      : Hosigraph.Internal.Khana.Racket
-- Description : A khana kept by khana-rkt (Racket, on redb), inside this process.
--
-- khana-rkt (@legacy/khana-rkt/@ in this repository) is a Datalog engine in Racket that keeps its indexes in a redb
-- file.  Racket CS is linked into the program (@libracketcs@) and booted once, on a thread of its own
-- (@legacy/khana-rkt/embed/khana_host.c@): Racket is called only from the thread that booted it, and that thread waits
-- for calls deactivated, so that Racket's other places can collect garbage meanwhile.  A call from any Haskell
-- thread is handed to it and waited for (a @safe@ foreign call, so the other Haskell threads go on).
--
-- What the Datalevin backend does with Clojure code ("Hosigraph.Internal.Khana.Dtlv"), this asks of
-- @khana/hosi.rkt@ as one EDN request each (@khana-op@): the entity, a page of datoms, the high end of an
-- index, a query, a transaction.  The answers have the shapes the Datalevin backend reads, so the khana above
-- them ("Hosigraph.Internal.Khana") reads both the same way.
--
-- The khana is the file @khana.redb@ in the khana's directory, with long entity ids.  Fulltext attributes are
-- refused (khana-rkt's search is not Datalevin's, and a khana made with one is not the other).
--
-- It is built only with the cabal flag @khana-racket@ (which links @libracketcs@); without it, opening one
-- says so.
module Hosigraph.Internal.Khana.Racket
  ( RacketPaths(..), defaultReaders, racketPathsUnder, racketPathsIn, racketPathsHome, racketPathsBundle, RacketError(..), racketAvailable, khanaIsRust
  , startRacket
  , Rkt, rktSchema, rktReplay, openRkt, closeRkt
  , rktTransact, rktEntity, rktEntities, rktEntityAndCount, rktDatomCount, rktDatoms, rktDatomPage
  , rktHighest, rktHighestIn, rktLookupValues, rktQueryCells, rktQueryMany, rktRetractRanges, rktCompactTo, rktBackfillTuples
  , rktSchemaAttrs, rktSync
    -- * Text we send (pure; for the tests)
  , rktVal, rktKw, rktSchemaEdn
  ) where

import           Control.Exception
import           Control.Monad
import qualified Data.ByteString as B
import qualified Data.Map.Strict as M
import           Data.Maybe (catMaybes)
import           Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import qualified Data.Text.Encoding.Error as TE
import           System.Directory (createDirectoryIfMissing, makeAbsolute, canonicalizePath, listDirectory, doesFileExist)
import           System.FilePath ((</>))
import           System.Info (os)
import           Data.List (sort)
#ifdef KHANA_RACKET
import qualified GHC.Foreign as GHC
import           GHC.IO.Encoding (utf8)
import qualified Data.ByteString.Unsafe as BU
import           Foreign hiding (void)
import           Foreign.C.String
import           Foreign.C.Types
#endif

import           Takka.Edn
import           Takka.Syntax (Cell(..), Input(..), Query(..), parseQuery)
import           Takka.Types
import           Hosigraph.Internal.Event (HosiError(SchemaRefused))
import           Hosigraph.Internal.Khana.Dtlv (DtlvOp(..), ednStr, ednKw, ednVal, shapeRows, pulled, wrongType, legacyCoercion)

-- | Whether the in-process khana this was built with is the Rust one (khana-rs, the cabal flag @khana-rust@, on by
-- default) and not khana-rkt: it needs no paths.
khanaIsRust :: Bool
#ifdef KHANA_RUST
khanaIsRust = True
#else
khanaIsRust = False
#endif

-- | Where Racket's own files are, and khana-rkt's door.
data RacketPaths = RacketPaths
  { rpBootDir     :: FilePath   -- ^ @petite.boot@, @scheme.boot@, @racket.boot@
  , rpCollectsDir :: FilePath   -- ^ Racket's @collects@
  , rpConfigDir   :: FilePath   -- ^ Racket's @etc@ (its @config.rktd@)
  , rpEmbedRkt    :: FilePath   -- ^ @khana-rkt/khana/embed.rkt@ (compiled: @raco make@)
  , rpReaders     :: Int        -- ^ how many reader places read the khana beside Racket's own thread (0: none, every
                                --   read on that thread).  One pool for the process, grown to the most asked for; each
                                --   is some 60 MB, started at the first read.  The helpers below give 'defaultReaders'.
  } deriving (Eq, Show)

-- | Four readers.
defaultReaders :: Int
defaultReaders = 4

-- | The paths of Ubuntu's @racket@ package, and khana-rkt at the given directory.
racketPathsUnder :: FilePath -> RacketPaths
racketPathsUnder khanaRkt = RacketPaths "/usr/lib/racket" "/usr/share/racket/collects" "/etc/racket" (khanaRkt </> "khana" </> "embed.rkt") defaultReaders

-- | The paths of a Racket installed under a prefix (@./configure --prefix=…@, then @make install@), and khana-rkt at
-- the given directory.
racketPathsIn :: FilePath -> FilePath -> RacketPaths
racketPathsIn prefix khanaRkt =
  RacketPaths (prefix </> "lib" </> "racket") (prefix </> "share" </> "racket" </> "collects") (prefix </> "etc" </> "racket")
              (khanaRkt </> "khana" </> "embed.rkt") defaultReaders

-- | The paths of a Racket from racket-lang.org (its top directory: the one with @collects@ in it), on macOS or
-- Windows, and khana-rkt at the given directory.  The boot files are in the Racket framework on macOS (under
-- @lib/Racket.framework/Versions/<version>@, looked for here), beside the DLL (in @lib@) on Windows; elsewhere this
-- is 'racketPathsIn'.
racketPathsHome :: FilePath -> FilePath -> IO RacketPaths
racketPathsHome home khanaRkt = case os of
  "darwin"  -> do
    let versions = home </> "lib" </> "Racket.framework" </> "Versions"
    -- the first version, in name order, that has both its library and its boot files: as
    -- legacy/khana-rkt/scripts/racket-link-lib.sh picks the library, so the boot files are that library's own
    vs <- sort <$> (listDirectory versions `catch` \(_ :: IOException) -> pure [])
    let complete v = do
          lib <- doesFileExist (versions </> v </> "Racket")
          boots <- filterM (\d -> doesFileExist (d </> "petite.boot")) [versions </> v </> "boot", versions </> v]
          pure [ b | lib, b <- take 1 boots ]
    found <- concat <$> mapM complete vs
    case found of
      boot : _ -> pure (at boot)
      []       -> ioError (userError ("racketPathsHome: no version in " ++ versions ++ " has both Racket and boot/petite.boot"))
  "mingw32" -> pure (at (home </> "lib"))
  _         -> pure (racketPathsIn home khanaRkt)
  where at boot = RacketPaths boot (home </> "collects") (home </> "etc") (khanaRkt </> "khana" </> "embed.rkt") defaultReaders

-- | A bundle made by @legacy/khana-rkt/scripts/bundle-racket.sh@: Racket's boot files, its collects (compiled) and
-- khana-rkt (compiled, with its store) in one directory that can be moved anywhere.
--
-- > dir/boot/{petite,scheme,racket}.boot   dir/collects/   dir/etc/config.rktd
-- > dir/khana-rkt/khana/embed.rkt (and the rest, compiled)   dir/khana-rkt/store/target/release/libkhana_store.so
racketPathsBundle :: FilePath -> RacketPaths
racketPathsBundle dir =
  RacketPaths (dir </> "boot") (dir </> "collects") (dir </> "etc") (dir </> "khana-rkt" </> "khana" </> "embed.rkt") defaultReaders

-- | What khana-rkt said when it refused (its words as they are, so that a unique-constraint refusal reads as
-- Datalevin's does), or that the host could not run.
newtype RacketError = RacketError String

instance Show RacketError where show (RacketError s) = s

instance Exception RacketError

-- | An open khana of khana-rkt: its handle, the schema it was opened with, and, while history is folded in, whether
-- the world asked for legacy replay ('Hosigraph.Internal.Khana.forReplay'; 'Nothing' for an ordinary write).
data Rkt = Rkt { rktHandle :: !Int, rktSchema :: Schema, rktReplay :: Maybe Bool, rktReaders :: !Int }

-- ---------------------------------------------------------------------------
-- The host (khana_host.c)

#ifdef KHANA_RACKET
foreign import ccall safe "khr_start"
  c_khr_start :: CString -> CString -> CString -> CString -> CString -> CSize -> IO CInt
foreign import ccall safe "khr_call"
  c_khr_call :: CString -> Ptr () -> CInt -> Ptr (Ptr Word8) -> Ptr CSize -> IO CInt
foreign import ccall safe "khr_call_reply"
  c_khr_call_reply :: CString -> Ptr () -> CInt -> Ptr (Ptr Word8) -> Ptr CSize -> IO CInt
foreign import ccall unsafe "khr_free"
  c_khr_free :: Ptr Word8 -> IO ()

racketAvailable :: Bool
racketAvailable = True

-- | Boot Racket and load khana-rkt's door, once for the process (later calls with the same paths do nothing; with
-- other paths they are refused).  The paths are made canonical first, so that two spellings of one place
-- (@/opt/b@, @/opt/./b@, a symbolic link) are the same Racket.
startRacket :: RacketPaths -> IO ()
startRacket p = do
  [boot, collects, config, embed] <- mapM canonicalizePath [rpBootDir p, rpCollectsDir p, rpConfigDir p, rpEmbedRkt p]
  -- UTF-8, as Racket reads them (withCString would use the locale's encoding: on Windows a code page)
  let utf8Path = GHC.withCString utf8
  utf8Path boot $ \b -> utf8Path collects $ \c -> utf8Path config $ \g ->
    utf8Path embed $ \e -> allocaBytes 512 $ \err -> do
      r <- c_khr_start b c g e err 512
      unless (r == 0) $ peekCString err >>= throwIO . RacketError

data Arg = AInt Int64 | ABytes B.ByteString

-- the C struct khr_arg: int kind; int64_t i; const uint8_t *p; size_t len (32 bytes, 8-aligned)
argSize :: Int
argSize = 32

call, callReply :: String -> [Arg] -> IO B.ByteString
-- | On Racket's own thread.
call = callBy c_khr_call
-- | Handed to a reader place on Racket's thread, and its answer waited for on this one (@khr_call_reply@: the reply and
-- its tag are added to the arguments).
callReply = callBy c_khr_call_reply

callBy :: (CString -> Ptr () -> CInt -> Ptr (Ptr Word8) -> Ptr CSize -> IO CInt) -> String -> [Arg] -> IO B.ByteString
callBy c_fn fn args =
  withCString fn $ \cfn -> allocaBytes (argSize * max 1 (length args)) $ \arr ->
    withArgs arr (zip [0 ..] args) $
      alloca $ \outP -> alloca $ \lenP -> do
        r <- c_fn cfn (castPtr arr) (fromIntegral (length args)) outP lenP
        case r of
          0 -> do
            out <- peek outP
            n   <- peek lenP
            B.packCStringLen (castPtr out, fromIntegral n) `finally` c_khr_free out
          -1 -> throwIO (RacketError "khana-rkt: Racket is not started (startRacket)")
          -3 -> throwIO (RacketError "khana-rkt: a reader's answer was lost (no memory to copy it)")
          _  -> throwIO (RacketError ("khana-rkt: no door function " ++ fn ++ ", or wrong arguments"))
  where
    withArgs _ [] k = k
    withArgs arr ((i, a) : rest) k = do
      let at = arr `plusPtr` (i * argSize)
      case a of
        AInt n -> do
          pokeByteOff at 0 (0 :: CInt)
          pokeByteOff at 8 n
          pokeByteOff at 16 nullPtr
          pokeByteOff at 24 (0 :: CSize)
          withArgs arr rest k
        ABytes b -> BU.unsafeUseAsCStringLen b $ \(ptr, len) -> do
          pokeByteOff at 0 (1 :: CInt)
          pokeByteOff at 8 (0 :: Int64)
          pokeByteOff at 16 ptr
          pokeByteOff at 24 (fromIntegral len :: CSize)
          withArgs arr rest k
#else
racketAvailable :: Bool
racketAvailable = False

startRacket :: RacketPaths -> IO ()
startRacket _ = throwIO (RacketError "khana-rkt: this hosigraph was built without the khana-racket flag (cabal build -f khana-racket)")

data Arg = AInt Int | ABytes B.ByteString

call, callReply :: String -> [Arg] -> IO B.ByteString
call _ _ = throwIO (RacketError "khana-rkt: this hosigraph was built without the khana-racket flag")
callReply = call
#endif

-- | The answer of a door function: @[:ok value]@, or @[:error "…"]@ thrown as 'RacketError'.
answerOf :: String -> B.ByteString -> IO Edn
answerOf what b = case readEdn (TE.decodeUtf8With TE.lenientDecode b) of
  Right (EVec [EKw "ok", v])         -> pure (keywordsBack v)
  Right (EVec [EKw "error", EStr m]) -> throwIO (RacketError (T.unpack m))
  _ -> throwIO (RacketError ("khana-rkt: an answer we did not expect (" ++ what ++ "): " ++ take 400 (show b)))

-- | A keyword EDN cannot spell comes back as @(hosi/kw "text")@ (see khana/hosi.rkt).
keywordsBack :: Edn -> Edn
keywordsBack e = case e of
  EList [ESym "hosi/kw", EStr t] -> EKw t
  EVec xs  -> EVec (map keywordsBack xs)
  EList xs -> EList (map keywordsBack xs)
  ESet xs  -> ESet (map keywordsBack xs)
  EMap kvs -> EMap [ (keywordsBack k, keywordsBack v) | (k, v) <- kvs ]
  _        -> e

-- | A write (or anything) of khana-op, on Racket's own thread.
op :: Rkt -> Text -> IO Edn
op r req = answerOf "khana-op" =<< call "khana-op" [AInt (fromIntegral (rktHandle r)), ABytes (TE.encodeUtf8 req)]

-- | A read that may be long (a query, a scan): by a reader place, beside the other reads and the writes, from the
-- newest commit when it starts (so a read after a write that has returned sees it).  Racket's own thread only hands it
-- over.  A khana with no readers reads on that thread ('op').
--
-- A point read (an entity, a lookup, the high end of an index) stays on Racket's thread: it takes some tens of
-- microseconds there, less than handing it to a reader and back (some 150), while a query of a few milliseconds is
-- read about three times as fast by four readers as by that one thread.
readOp :: Rkt -> Text -> IO Edn
readOp r req
  | rktReaders r > 0 = answerOf "khana-op-async" =<< callReply "khana-op-async" [AInt (fromIntegral (rktHandle r)), ABytes (TE.encodeUtf8 req)]
  | otherwise        = op r req

bad :: String -> IO a
bad = throwIO . RacketError . ("khana-rkt: " ++)

-- ---------------------------------------------------------------------------
-- Text we send

-- | A keyword: as @ednKw@ writes it when EDN can spell it, else @#hosi/kw "text"@.
rktKw :: Keyword -> Text
rktKw k
  | "(keyword " `T.isPrefixOf` t = "#hosi/kw " <> ednStr (kwText k)
  | otherwise = t
  where t = ednKw k

-- | A value, with its keywords as 'rktKw' writes them.
rktVal :: Value -> Either String Text
rktVal v = case v of
  VKw k     -> Right (rktKw k)
  VTuple xs -> (\ps -> "[" <> T.unwords ps <> "]") <$> mapM (maybe (Right "nil") rktVal) xs
  _         -> ednVal v

-- | The schema as khana-rkt reads it (Datalevin's words).
rktSchemaEdn :: Schema -> Text
rktSchemaEdn sch = "{" <> T.intercalate " " [ rktKw k <> " " <> one s | (k, s) <- M.toList sch ] <> "}"
  where
    one (AttrSchema t c u ps _) = "{" <> T.unwords (catMaybes [typ t, card c, uniq u, parts ps]) <> "}"
    parts ps = if null ps then Nothing else Just (":db/tupleAttrs [" <> T.unwords (map rktKw ps) <> "]")
    typ t = case t of
      TAny     -> Nothing
      TString  -> Just ":db/valueType :db.type/string"
      TLong    -> Just ":db/valueType :db.type/long"
      TDouble  -> Just ":db/valueType :db.type/double"
      TBool    -> Just ":db/valueType :db.type/boolean"
      TKeyword -> Just ":db/valueType :db.type/keyword"
      TRef     -> Just ":db/valueType :db.type/ref"
      TUuid    -> Just ":db/valueType :db.type/uuid"
    card c = case c of One -> Nothing; Many -> Just ":db/cardinality :db.cardinality/many"
    uniq u = case u of
      NotUnique      -> Nothing
      UniqueIdentity -> Just ":db/unique :db.unique/identity"
      UniqueValue    -> Just ":db/unique :db.unique/value"

vals :: [Value] -> IO Text
vals vs = either bad (pure . T.unwords) (mapM rktVal vs)

one :: Value -> IO Text
one v = either bad pure (rktVal v)

-- ---------------------------------------------------------------------------
-- Opening

-- | Open (making it if needed) the khana in this directory, with this schema laid over the one the file keeps.
-- A schema with a fulltext attribute is refused.
openRkt :: Int -> FilePath -> Schema -> IO Rkt
openRkt readers dir schema = do
  case [ k | (k, a) <- M.toList schema, asFulltext a ] of
    [] -> pure ()
    ks -> bad ("the attribute(s) " ++ unwords (map (T.unpack . kwText) ks)
               ++ " are fulltext, and khana-rkt's search is not Datalevin's: this backend does not take them yet")
  createDirectoryIfMissing True dir
  path <- makeAbsolute (dir </> "khana.redb")
  e <- answerOf "khana-open-file" =<< call "khana-open-file"
         [ABytes (TE.encodeUtf8 (T.pack path)), ABytes (TE.encodeUtf8 (rktSchemaEdn schema)), ABytes "long", AInt (fromIntegral (max 0 readers))]
  case e of
    EInt h -> pure (Rkt (fromInteger h) schema Nothing (max 0 readers))
    _      -> bad ("a handle: " ++ T.unpack (renderEdn e))

closeRkt :: Rkt -> IO ()
closeRkt r = void (answerOf "khana-close" =<< call "khana-close" [AInt (fromIntegral (rktHandle r))])
  `catch` \(_ :: RacketError) -> pure ()

-- ---------------------------------------------------------------------------
-- Writes

-- | Apply facts in one atomic transaction (in the order given).  A typed attribute takes a value of its type,
-- checked here as the Datalevin backend checks it ('wrongType'): khana-rkt itself looks only at refs and tuples.
rktTransact :: Rkt -> [DtlvOp] -> IO ()
rktTransact _ [] = pure ()
rktTransact r ops = do
  forM_ ops $ \o -> forM_ (wrongType (rktSchema r) o) $ \msg ->
    case (rktReplay r, legacyCoercion (rktSchema r) o) of
      -- Folding history, a value of the coercions that worlds before rc.2 hold is a refusal of the schema, never of
      -- the batch: it must not be taken for a refused write and cut from the log.  With legacy replay, Datalevin
      -- coerces it; khana-rkt does not (yet), so the world is recovered with a Datalevin backend.
      (Just True, True)  -> throwIO (SchemaRefused (msg ++ ". KhanaRacket does not replay the coercions of a pre-rc.2 world (hcLegacyReplay): "
                                                    ++ "recover it with a Datalevin backend (KhanaDtlvRepl or KhanaDatalevinJvm), then open it with KhanaRacket."))
      (Just False, True) -> throwIO (SchemaRefused (msg ++ ". For a pre-rc.2 world, back it up and reopen a copy with its original schema "
                                                    ++ "and legacy replay enabled (hcLegacyReplay = True), with a Datalevin backend: KhanaRacket does not replay those coercions."))
      _                  -> throwIO (RacketError msg)
  forms <- mapM opText ops
  void (op r ("{:op :transact :ops [" <> T.unwords forms <> "]}"))

opText :: DtlvOp -> IO Text
opText o = case o of
  DAdd e a v     -> form ":db/add" e a v
  DRetract e a v -> form ":db/retract" e a v
  where form h e a v = (\vt -> "[" <> h <> " " <> T.pack (show e) <> " " <> rktKw a <> " " <> vt <> "]") <$> one v

-- | Take out every own fact of the entities in these ranges (inclusive), and put one more fact in, in one
-- transaction.  The number of facts taken out.
rktRetractRanges :: Rkt -> [(EntityId, EntityId)] -> DtlvOp -> IO Integer
rktRetractRanges r ranges extra = do
  x <- opText extra
  e <- op r ("{:op :retract-ranges :ranges [" <> T.unwords [ "[" <> T.pack (show lo) <> " " <> T.pack (show hi) <> "]" | (lo, hi) <- ranges ]
             <> "] :extra " <> x <> "}")
  case e of
    EInt n -> pure n
    _      -> bad ("a count of retracted facts: " ++ T.unpack (renderEdn e))

-- | Every datom, compacted, into the file @khana.redb@ of a new directory (made if it is not there).
rktCompactTo :: Rkt -> FilePath -> IO ()
rktCompactTo r dst = do
  createDirectoryIfMissing True dst
  path <- makeAbsolute (dst </> "khana.redb")
  void (op r ("{:op :copy-to :path " <> ednStr (T.pack path) <> "}"))

-- | Make the tuples the file does not have yet out of their parts, 2000 entities a write.  khana-rs only.
rktBackfillTuples :: Rkt -> IO ()
rktBackfillTuples r = go "0"
  where
    go lo = do
      e <- op r ("{:op :backfill-tuples :lo " <> lo <> " :n 2000}")
      case e of
        ENil   -> pure ()
        EInt n -> go (T.pack (show n))
        _      -> bad ("where to go on backfilling: " ++ T.unpack (renderEdn e))

-- | The attributes of the schema the file keeps: every one it was ever opened with (khana-rkt lays the schema it is
-- given over the kept one, and never takes an attribute out).
rktSchemaAttrs :: Rkt -> IO [Keyword]
rktSchemaAttrs r = do
  e <- op r "{:op :schema-attrs}"
  case e of
    EVec xs -> forM xs $ \x -> case x of
      EKw a -> pure (Keyword a)
      _     -> bad ("an attribute: " ++ T.unpack (renderEdn x))
    _ -> bad ("attributes: " ++ T.unpack (T.take 200 (renderEdn e)))

-- | Make what was written so far durable (an ordinary write is not, until a later durable one or the close).
rktSync :: Rkt -> IO ()
rktSync r = void (op r "{:op :sync}")

-- ---------------------------------------------------------------------------
-- Reads

value :: Edn -> IO Value
value = either bad pure . ednToValue

entityOf :: Edn -> IO (M.Map Keyword [Value])
entityOf e = case e of
  EVec rows -> do
    ps <- forM rows $ \row -> case row of
      EVec [EKw a, v] -> (\x -> (Keyword a, x)) <$> value v
      _               -> bad ("an entity row: " ++ T.unpack (renderEdn row))
    pure (fmap reverse (foldl (\m (a, x) -> M.insertWith (++) a [x] m) M.empty ps))
  _ -> bad ("an entity: " ++ T.unpack (renderEdn e))

datomsOf :: Edn -> IO [Datom]
datomsOf e = case e of
  EVec rows -> forM rows $ \row -> case row of
    EVec [EInt x, EKw a, v] -> Datom (fromInteger x) (Keyword a) <$> value v
    _                       -> bad ("a datom row: " ++ T.unpack (renderEdn row))
  _ -> bad ("datoms: " ++ T.unpack (renderEdn e))

rktEntity :: Rkt -> EntityId -> IO (M.Map Keyword [Value])
rktEntity r e = entityOf =<< op r ("{:op :entity :e " <> T.pack (show e) <> "}")

rktEntities :: Rkt -> [EntityId] -> IO [M.Map Keyword [Value]]
rktEntities _ [] = pure []
rktEntities r es = do
  e <- op r ("{:op :entities :es [" <> T.unwords (map (T.pack . show) es) <> "]}")
  case e of
    EVec xs | length xs == length es -> mapM entityOf xs
    _ -> bad ("entities: " ++ T.unpack (T.take 200 (renderEdn e)))

rktEntityAndCount :: Rkt -> EntityId -> IO (M.Map Keyword [Value], Integer)
rktEntityAndCount r e = do
  x <- op r ("{:op :entity-and-count :e " <> T.pack (show e) <> "}")
  case x of
    EVec [m, EInt n] -> (\ent -> (ent, n)) <$> entityOf m
    _ -> bad ("an entity and a count: " ++ T.unpack (renderEdn x))

rktDatomCount :: Rkt -> IO Integer
rktDatomCount r = do
  e <- op r "{:op :count}"
  case e of
    EInt n -> pure n
    _      -> bad ("a count: " ++ T.unpack (renderEdn e))

rktDatoms :: Rkt -> IO [Datom]
rktDatoms r = datomsOf =<< readOp r "{:op :datoms}"

-- | A page of datoms, as 'Hosigraph.Internal.Khana.Dtlv.dtlvDatomPage' gives it.
rktDatomPage :: Rkt -> Maybe EntityId -> Int -> IO ([Datom], Maybe EntityId)
rktDatomPage r lo n = do
  e <- readOp r ("{:op :page :lo " <> maybe "nil" (T.pack . show) lo <> " :n " <> T.pack (show (max 1 n)) <> "}")
  case e of
    EVec [ds, ENil]    -> (\x -> (x, Nothing)) <$> datomsOf ds
    EVec [ds, EInt nx] -> (\x -> (x, Just (fromInteger nx))) <$> datomsOf ds
    _ -> bad ("a page: " ++ T.unpack (T.take 200 (renderEdn e)))

cursor :: Maybe (Value, EntityId) -> IO Text
cursor c = case c of
  Nothing     -> pure "nil"
  Just (v, e) -> (\vt -> "[" <> vt <> " " <> T.pack (show e) <> "]") <$> one v

-- | As 'Hosigraph.Internal.Khana.Dtlv.dtlvHighest'.
rktHighest :: Rkt -> Keyword -> Maybe (Value, EntityId) -> Int -> IO [Datom]
rktHighest r a cur n = do
  c <- cursor cur
  datomsOf =<< op r ("{:op :highest :a " <> rktKw a <> " :cur " <> c <> " :n " <> T.pack (show (max 1 n)) <> "}")

-- | As 'Hosigraph.Internal.Khana.Dtlv.dtlvHighestIn'.
rktHighestIn :: Rkt -> Keyword -> [Value] -> Maybe (Value, EntityId) -> Int -> IO [Datom]
rktHighestIn r a keys cur n = do
  c <- cursor cur
  ks <- vals keys
  datomsOf =<< op r ("{:op :highest-in :a " <> rktKw a <> " :keys [" <> ks <> "] :cur " <> c <> " :n " <> T.pack (show (max 1 n)) <> "}")

rktLookupValues :: Rkt -> Keyword -> [Value] -> IO (M.Map Value EntityId)
rktLookupValues _ _ [] = pure M.empty
rktLookupValues r a vs = do
  t <- vals vs
  e <- op r ("{:op :lookup :a " <> rktKw a <> " :vs [" <> t <> "]}")
  case e of
    EVec rows -> fmap (M.fromList . catMaybes) $ forM rows $ \row -> case row of
      EVec [v, EInt x] -> (\v' -> Just (v', fromInteger x)) <$> value v
      EVec [_, ENil]   -> pure Nothing
      _                -> bad ("a lookup row: " ++ T.unpack (renderEdn row))
    _ -> bad ("lookups: " ++ T.unpack (T.take 200 (renderEdn e)))

inputText :: Input -> IO Text
inputText i = case i of
  InScalar v   -> one v
  InColl vs    -> (\t -> "[" <> t <> "]") <$> vals vs
  InRel rs     -> (\ts -> "[" <> T.unwords ts <> "]") <$> mapM (fmap (\t -> "[" <> t <> "]") . vals) rs
  InRules _    -> bad "rules (InRules) cannot be sent to khana-rkt as parsed rules; send them as EDN text (InRulesEdn)"
  InRulesEdn t -> pure ("#hosi/rules " <> ednStr t)

query :: Text -> [Input] -> IO (Text, Edn -> IO [[Cell]])
query txt inputs = do
  shape <- either (bad . ("query: " ++)) (pure . qShape) (readEdn txt >>= parseQuery)
  ins <- mapM inputText inputs
  let req = "[" <> ednStr txt <> " [" <> T.unwords ins <> "]]"
      cells e = do
        rows <- either bad pure (shapeRows shape e)
        forM rows (mapM cell)
  pure (req, cells)
  where
    cell x = case x of
      EMap _ -> either bad (pure . CPull) (pulled x)
      _      -> CVal <$> value x

-- | A Datalog query written as EDN; the rows as the Datalevin backend gives them.
rktQueryCells :: Rkt -> Text -> [Input] -> IO [[Cell]]
rktQueryCells r txt inputs = do
  (req, cells) <- query txt inputs
  e <- readOp r ("{:op :query-many :qs [" <> req <> "]}")
  case e of
    EVec [x] -> cells x
    _        -> bad ("an answer of one query: " ++ T.unpack (T.take 200 (renderEdn e)))

-- | Many queries, against one snapshot.
rktQueryMany :: Rkt -> [(Text, [Input])] -> IO [[[Cell]]]
rktQueryMany _ [] = pure []
rktQueryMany r qs = do
  prepared <- mapM (uncurry query) qs
  e <- readOp r ("{:op :query-many :qs [" <> T.unwords (map fst prepared) <> "]}")
  case e of
    EVec xs | length xs == length prepared -> zipWithM snd prepared xs
    _ -> bad ("a batch answer of the wrong shape: " ++ T.unpack (T.take 200 (renderEdn e)))
