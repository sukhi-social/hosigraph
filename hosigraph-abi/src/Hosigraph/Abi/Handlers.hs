-- SPDX-License-Identifier: BlueOak-1.0.0
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE ScopedTypeVariables #-}
-- |
-- Module      : Hosigraph.Abi.Handlers
-- Description : One handler per operation of "Hosigraph.Abi.Api": decode the arguments, call hosigraph, encode the answer.
--
-- The handlers speak to a 'Backend', a record of the functions of "Hosigraph" that they use.  The
-- real one is 'realBackend'; a test can put its own in its place, which is how the operations are
-- tried here without a Datalevin to run them against.
module Hosigraph.Abi.Handlers
  ( Backend(..), realBackend, unattached
  , handlers
  , guarded
  ) where

import qualified Control.Exception as E
import qualified Data.Map.Strict as M
import           Data.Text (Text)
import qualified Data.Text as T

import           Hosigraph
import           Hosigraph.Abi.Codec
import           Setu.Codec (ToEdn(..))
import           Setu.Dispatch (Failure(..), Handler)
import           Setu.Ticket (Status(..))
import           Takka.Edn (Edn(..), readEdn)
import           Takka.Syntax (parseQuery)
import           Takka.Types (TakkaError(..))

-- | The functions of "Hosigraph" that the operations use, without the 'Hosi' they work on.
data Backend = Backend
  { bWrite          :: [Cond] -> [Op] -> IO (Either [Cond] WriteReport)
  , bWriteMany      :: [[Op]] -> IO [Either HosiError WriteReport]
  , bSeal           :: IO (Maybe SealReport)
  , bBackup         :: FilePath -> IO BackupDone
  , bGetEntities    :: [HosiId] -> IO [M.Map Keyword [Value]]
  , bLookupIds      :: Keyword -> [Value] -> IO [Maybe HosiId]
  , bHighest        :: Keyword -> Maybe (Value, HosiId) -> Int -> IO [Datom]
  , bHighestIn      :: Keyword -> [Value] -> Maybe (Value, HosiId) -> Int -> IO [Datom]
  , bIndexPage      :: IndexSource -> Maybe IndexCursor -> Int -> IO IndexPage
  , bQueryMany      :: [(Text, [Input])] -> IO [[[Value]]]
  , bQueryCellsMany :: [(Text, [Input])] -> IO [[[Cell]]]
  , bHistory        :: HosiId -> IO [Event]
  , bHistoryTrace   :: HosiId -> IO ([Event], LookupTrace)
  , bVerify         :: IO [String]
  , bStats          :: IO Stats
  , bRebuildKhana   :: IO ()
  , bErase          :: [Erasure] -> IO EraseReport
  , bClean          :: CleanOptions -> IO CleanReport
  , bFreeze         :: FreezeOptions -> IO FreezeReport
  }

realBackend :: Hosi -> Backend
realBackend h = Backend
  { bWrite = writeIf h, bWriteMany = writeMany h, bSeal = seal h, bBackup = backup h
  , bGetEntities = getEntities h, bLookupIds = lookupIds h, bHighest = highest h, bHighestIn = highestIn h, bQueryMany = queryMany h, bQueryCellsMany = queryCellsMany h
  , bIndexPage = indexPage h
  , bHistory = history h, bHistoryTrace = historyTrace h
  , bVerify = verify h, bStats = stats h, bRebuildKhana = rebuildKhana h
  , bErase = erase h, bClean = clean h, bFreeze = freeze h }

-- | The backend of a connection that was opened without a database: every operation is refused
-- (the reserved @ping@ and @abi@ are the dispatcher's, and still answer).
unattached :: Backend
unattached = Backend
  { bWrite = \_ _ -> no0, bWriteMany = no1, bSeal = no0, bBackup = no1, bGetEntities = no1, bLookupIds = \_ _ -> no0, bHighest = \_ _ _ -> no0, bHighestIn = \_ _ _ _ -> no0, bQueryMany = no1
  , bIndexPage = \_ _ _ -> no0
  , bQueryCellsMany = no1, bHistory = no1, bHistoryTrace = no1
  , bVerify = no0, bStats = no0, bRebuildKhana = no0
  , bErase = no1, bClean = no1, bFreeze = no1 }
  where
    no0 :: IO b
    no0 = E.throwIO (BadArgument "this connection has no database: open was not given :dir")
    no1 :: a -> IO b
    no1 _ = no0

-- | The handlers, by the names of the operations in the 'Hosigraph.Abi.Api.api'.
handlers :: Backend -> [(Text, Handler)]
handlers b =
  [ ("write",            writeHandler b)
  , ("write-many",       run decBatches  (bWriteMany b)      (EVec . map encWriteResult))
  , ("seal",             run none        (const (bSeal b))   toEdn)
  , ("backup",           run decDir      (bBackup b)         toEdn)
  , ("get-entities",     run decIds      (\rs -> resolveRefs b rs >>= bGetEntities b)    toEdn)
  , ("highest",          run decHighest  (\(a, c, n) -> bHighest b a c n) encPlaces)
  , ("highest-in",       run decHighestIn (\(a, ks, c, n) -> bHighestIn b a ks c n) encKeyedPlaces)
  , ("index-page",       run decIndexPage (\(s, c, n) -> bIndexPage b s c n) encIndexPage)
  , ("query-many",       run decQueries  (\qs -> readable qs >> bQueryMany b qs)      toEdn)
  , ("query-cells-many", run decQueries  (\qs -> readable qs >> bQueryCellsMany b qs) toEdn)
  , ("history",          run decId       (\r -> resolveRef b r >>= bHistory b)        toEdn)
  , ("history-trace",    run decId       (\r -> resolveRef b r >>= bHistoryTrace b)   encTrace)
  , ("verify",           run none        (const (bVerify b)) toEdn)
  , ("stats",            run none        (const (bStats b))  toEdn)
  , ("rebuild-khana",    run none        (const (bRebuildKhana b)) (const ENil))
  , ("erase",            run decErasures (bErase b)          encEraseReport)
  , ("clean",            run decCleanOptions  (bClean b)     encCleanReport)
  , ("freeze",           run decFreezeOptions (bFreeze b)    encFreezeReport)
  ]
  where none _ = Right ()

-- | Resolve one reference a read operation was given.  A lookup that names no entity is a bad argument
-- (unlike a numeric id, which may simply have no facts).
resolveRef :: Backend -> Ref -> IO HosiId
resolveRef b r = case r of
  Id i -> pure i
  Tmp n -> E.throwIO (BadArgument ("a tmp ref (" ++ show n ++ ") names a new entity of a write, not one to read"))
  Lookup a v -> do
    found <- bLookupIds b a [v]
    case found of
      [Just i] -> pure i
      _        -> E.throwIO (BadArgument ("no entity has " ++ show a ++ " " ++ show v))

resolveRefs :: Backend -> [Ref] -> IO [HosiId]
resolveRefs b = mapM (resolveRef b)

-- | @write@, with the conditions it may carry: when one does not hold, the answer is the error kind
-- @conflict@ (the call is refused on purpose, as any other, so it is @HOSI_ERR_APP@), and the message
-- is the conditions that failed.
writeHandler :: Backend -> Handler
writeHandler b args = case decWrite args of
  Left why -> pure (Left (Failure StInternal "decode" ("the arguments passed their shape but could not be read: " <> why)))
  Right (conds, ops) -> do
    r <- guarded (bWrite b conds ops)
    pure $ case r of
      Left f                -> Left f
      Right (Left failed)   -> Left (Failure StApp "conflict" (conflictMessage failed))
      Right (Right report)  -> Right (toEdn report)

-- | A query whose text takka cannot read is the caller's mistake, and is refused here (@parse-error@),
-- before any backend is asked. The real backend refuses it too, but with a 'Hosigraph.Khana.Dtlv.DtlvError',
-- a bare string that cannot be told from a backend that has failed (a JVM that died); left to it, a
-- caller's broken query would be answered as the library's own mistake.
readable :: [(Text, [Input])] -> IO ()
readable qs = mapM_ one (zip [0 :: Int ..] qs)
  where
    one (i, (txt, _)) = case readEdn txt >>= parseQuery of
      Left why -> E.throwIO (ParseError ("query " ++ show i ++ ": " ++ why))
      Right _  -> pure ()

-- | A handler from its three parts. A decoder that refuses what the 'Setu.Spec.Ty' let through is
-- our mistake, and is told as one.
run :: (Edn -> Either Text a) -> (a -> IO r) -> (r -> Edn) -> Handler
run dec act enc args = case dec args of
  Left why -> pure (Left (Failure StInternal "decode" ("the arguments passed their shape but could not be read: " <> why)))
  Right a  -> fmap enc <$> guarded (act a)

-- | What hosigraph and takka throw on purpose is the library's own refusal (the status
-- @HOSI_ERR_APP@, with the kind); anything else is left to the dispatcher (an I/O error, or the
-- library's own mistake).
guarded :: IO a -> IO (Either Failure a)
guarded act = (Right <$> act) `E.catches`
  [ E.Handler (\(e :: HosiError) -> let (k, m) = errorKind e in pure (Left (Failure StApp k (T.pack m))))
  , E.Handler (\(e :: TakkaError) -> pure (Left (takka e)))
  ]
  where
    takka e = case e of
      TxError m     -> Failure StApp "tx-error" (T.pack m)
      QueryError m  -> Failure StApp "query-error" (T.pack m)
      SchemaError m -> Failure StApp "schema-error" (T.pack m)
      ParseError m  -> Failure StApp "parse-error" (T.pack m)
