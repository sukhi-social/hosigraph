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

import qualified Hosigraph as P
import           Hosigraph.Abi.Codec
import           Setu.Codec (ToEdn(..))
import           Setu.Dispatch (Failure(..), Handler)
import           Setu.Ticket (Status(..))
import           Takka.Edn (Edn(..), readEdn)
import           Takka.Syntax (parseQuery)
import           Takka.Types (TakkaError(..))

-- | The functions of "Hosigraph" that the operations use, without the 'Hosi' they work on.
data Backend = Backend
  { bWrite          :: [P.Cond] -> [P.Op] -> IO (Either [P.Cond] P.WriteReport)
  , bWriteMany      :: [[P.Op]] -> IO [Either P.HosiError P.WriteReport]
  , bSeal           :: IO (Maybe P.SealReport)
  , bBackup         :: FilePath -> IO P.BackupDone
  , bGetEntities    :: [P.Id] -> IO [M.Map P.Keyword [P.Value]]
  , bHighest        :: P.Keyword -> Maybe (P.Value, P.Id) -> Int -> IO [P.Datom]
  , bHighestIn      :: P.Keyword -> [P.Value] -> Maybe (P.Value, P.Id) -> Int -> IO [P.Datom]
  , bIndexPage      :: P.IndexSource -> Maybe P.IndexCursor -> Int -> IO P.IndexPage
  , bQueryMany      :: [(Text, [P.Input], [P.ResultColumn])] -> IO [[[P.Value]]]
  , bQueryCellsMany :: [(Text, [P.Input], [P.ResultColumn])] -> IO [[[P.Cell]]]
  , bHistory        :: P.Id -> IO [P.Event]
  , bHistoryTrace   :: P.Id -> IO ([P.Event], P.LookupTrace)
  , bVerify         :: IO [String]
  , bStats          :: IO P.Stats
  , bRebuildKhana   :: IO ()
  , bErase          :: [P.Erasure] -> IO P.EraseReport
  , bMigrationStatus :: IO P.MigrationStatus
  , bMigratePrimaryIds :: Maybe [P.Id] -> IO P.MigrationStatus
  , bClean          :: P.CleanOptions -> IO P.CleanReport
  , bFreeze         :: P.FreezeOptions -> IO P.FreezeReport
  }

realBackend :: P.Hosi -> Backend
realBackend h = Backend
  { bWrite = P.writeIf h, bWriteMany = P.writeMany h, bSeal = P.seal h, bBackup = P.backup h
  , bGetEntities = P.getEntities h, bHighest = P.highest h, bHighestIn = P.highestIn h, bIndexPage = P.indexPage h, bQueryMany = P.queryMany h, bQueryCellsMany = P.queryCellsMany h
  , bHistory = P.history h, bHistoryTrace = P.historyTrace h
  , bVerify = P.verify h, bStats = P.stats h, bRebuildKhana = P.rebuildKhana h
  , bErase = P.erase h, bClean = P.clean h, bFreeze = P.freeze h
  , bMigrationStatus = P.migrationStatus h
  , bMigratePrimaryIds = \plan -> case plan of
      Nothing -> P.migrateMissingPrimaryIdsAsNumericStrings h
      Just ids -> P.migrateMissingPrimaryIdsProvided h ids }

-- | The backend of a connection that was opened without a database: every operation is refused
-- (the reserved @ping@ and @abi@ are the dispatcher's, and still answer).
unattached :: Backend
unattached = Backend
  { bWrite = \_ _ -> no0, bWriteMany = no1, bSeal = no0, bBackup = no1, bGetEntities = no1, bHighest = \_ _ _ -> no0, bHighestIn = \_ _ _ _ -> no0, bIndexPage = \_ _ _ -> no0, bQueryMany = no1
  , bQueryCellsMany = no1, bHistory = no1, bHistoryTrace = no1
  , bVerify = no0, bStats = no0, bRebuildKhana = no0
  , bErase = no1, bClean = no1, bFreeze = no1
  , bMigrationStatus = no0, bMigratePrimaryIds = no1 }
  where
    no0 :: IO b
    no0 = E.throwIO (P.BadArgument "this connection has no database: open was not given :dir")
    no1 :: a -> IO b
    no1 _ = no0

-- | The handlers, by the names of the operations in the 'Hosigraph.Abi.Api.api'.
handlers :: Backend -> [(Text, Handler)]
handlers b =
  [ ("write",            writeHandler b)
  , ("write-many",       run decBatches  (bWriteMany b)      (EVec . map encWriteResult))
  , ("seal",             run none        (const (bSeal b))   toEdn)
  , ("backup",           run decDir      (bBackup b)         toEdn)
  , ("get-entities",     run decIds      (bGetEntities b)    toEdn)
  , ("highest",          run decHighest  (\(a, c, n) -> bHighest b a c n) encPlaces)
  , ("highest-in",       run decHighestIn (\(a, ks, c, n) -> bHighestIn b a ks c n) encKeyedPlaces)
  , ("index-page",       run decIndexPage (\(s, c, n) -> bIndexPage b s c n) encIndexPage)
  , ("query-many",       run decQueries  (\qs -> readable qs >> bQueryMany b qs)      toEdn)
  , ("query-cells-many", run decQueries  (\qs -> readable qs >> bQueryCellsMany b qs) toEdn)
  , ("history",          run decId       (bHistory b)        toEdn)
  , ("history-trace",    run decId       (bHistoryTrace b)   encTrace)
  , ("verify",           run none        (const (bVerify b)) toEdn)
  , ("stats",            run none        (const (bStats b))  toEdn)
  , ("rebuild-khana",    run none        (const (bRebuildKhana b)) (const ENil))
  , ("erase",            run decErasures (bErase b)          encEraseReport)
  , ("migration-status", run none       (const (bMigrationStatus b)) toEdn)
  , ("migrate-primary-ids", run decMigrationPlan (bMigratePrimaryIds b) toEdn)
  , ("clean",            run decCleanOptions  (bClean b)     encCleanReport)
  , ("freeze",           run decFreezeOptions (bFreeze b)    encFreezeReport)
  ]
  where none _ = Right ()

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
readable :: [(Text, [P.Input], [P.ResultColumn])] -> IO ()
readable qs = mapM_ one (zip [0 :: Int ..] qs)
  where
    one (i, (txt, _, _)) = case readEdn txt >>= parseQuery of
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
  [ E.Handler (\(e :: P.HosiError) -> let (k, m) = errorKind e in pure (Left (Failure StApp k (T.pack m))))
  , E.Handler (\(e :: TakkaError) -> pure (Left (takka e)))
  ]
  where
    takka e = case e of
      TxError m     -> Failure StApp "tx-error" (T.pack m)
      QueryError m  -> Failure StApp "query-error" (T.pack m)
      SchemaError m -> Failure StApp "schema-error" (T.pack m)
      ParseError m  -> Failure StApp "parse-error" (T.pack m)
