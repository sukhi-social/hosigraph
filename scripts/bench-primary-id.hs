-- SPDX-License-Identifier: BlueOak-1.0.0
{-# LANGUAGE OverloadedStrings #-}
-- Measure what host primary ids cost: lookup resolution on every write/read against
-- using a warmed custom-id -> internal-id map, and primary-key validation at create.
--
--   cabal run hosigraph-bench-primary-id -- java /path/to/datalevin-standalone.jar [ENTITIES]
--
-- Writes use sync false so the numbers show CPU/query/transaction cost rather than disk fsync cost.
module Main (main) where

import           Control.Exception (bracket, finally)
import           Control.Monad
import qualified Data.Map.Strict as M
import           Data.Maybe (catMaybes)
import qualified Data.Text as T
import           Data.IORef
import           GHC.Clock (getMonotonicTime)
import           System.Directory
import           System.Environment (getArgs)
import           System.FilePath ((</>))
import           System.IO
import           Text.Printf (printf)

import           Hosigraph.Internal.Raw
import           Hosigraph.Internal.Khana.Dtlv (ednKw, ednStr, schemaEdn)
import           Hosigraph.Internal.Khana.Sidecar (Sidecar, newSidecar, sidecarRequest, stopSidecar)

main :: IO ()
main = do
  hSetBuffering stdout LineBuffering
  args <- getArgs
  (java, jar, rest) <- case args of
    (j : p : r) -> pure (j, p, r)
    _           -> ioError (userError "usage: hosigraph-bench-primary-id JAVA JAR [ENTITIES]")
  let n = case rest of (x : _) -> read x; _ -> 1000 :: Int
      backend = KhanaDatalevinJvm java jar
  tmp <- getTemporaryDirectory
  let root = tmp </> "hosigraph-bench-primary-id"
  removePathForcibly root
  createDirectoryIfMissing True root
  bracket (newKhanaRuntime backend) closeKhanaRuntime $ \rt -> do
    let cfg0 = defaultConfig { hcKhanaBackend = backend, hcSync = False }
        open cfg dir sch = openHosiShared rt cfg dir sch
    (do writeAndLookup cfg0 open n root
        createCost cfg0 open (min 500 n) root
        datalevinInternal java jar n root) `finally` removePathForcibly root

pk :: PrimaryKey
pk = PrimaryKey "bench/public-id" TString

schemaWithId :: Schema
schemaWithId = M.fromList
  [ ("bench/public-id",   identity (attr TString))
  , ("bench/uncached-id", uniqueValue (attr TString))  -- same shape, but outside hcPrimaryKey's cache
  , ("bench/value",       attr TString) ]

schemaNoId :: Schema
schemaNoId = M.fromList [ ("bench/value", attr TString) ]

keyAt :: Int -> T.Text
keyAt i = T.pack ("u" ++ show i)

valueAt :: Int -> T.Text
valueAt i = T.pack ("v" ++ show i)

timed :: IO a -> IO (a, Double)
timed act = do
  t0 <- getMonotonicTime
  r <- act
  t1 <- getMonotonicTime
  pure (r, t1 - t0)

report :: String -> Int -> Int -> IO () -> IO ()
report label rounds opsInRound act = do
  act  -- warm the path being measured
  ts <- forM [1 .. rounds] $ \_ -> snd <$> timed (replicateM_ opsInRound act)
  let total = sum ts
      per = total / fromIntegral (rounds * opsInRound)
      best = minimum ts / fromIntegral opsInRound
      worst = maximum ts / fromIntegral opsInRound
  printf "  %-54s %8.3f ms/op   best %7.3f worst %7.3f\n" label (per * 1000) (best * 1000) (worst * 1000)

reportBatch :: String -> Int -> IO () -> IO ()
reportBatch label rounds act = do
  act
  ts <- forM [1 .. rounds] $ \_ -> snd <$> timed act
  let mean = sum ts / fromIntegral rounds
  printf "  %-54s %8.3f ms/batch best %7.3f worst %7.3f\n" label (mean * 1000) (minimum ts * 1000) (maximum ts * 1000)

populate :: Hosi -> Int -> IO ()
populate h n = forM_ [0, 100 .. n - 1] $ \start -> do
  let end = min (n - 1) (start + 99)
      ops = concat
        [ [ Create (Tmp i) "bench/public-id" (Lit (VStr (keyAt i)))
          , Create (Tmp i) "bench/uncached-id" (Lit (VStr (keyAt i)))
          , Create (Tmp i) "bench/value"       (Lit (VStr (valueAt i))) ]
        | i <- [start .. end] ]
  void (write h ops)

writeAndLookup :: HosiConfig -> (HosiConfig -> FilePath -> Schema -> IO Hosi) -> Int -> FilePath -> IO ()
writeAndLookup cfg0 open n root = do
  putStrLn ("== lookup every time vs warmed custom-id -> internal-id map (" ++ show n ++ " entities) ==")
  let cfg = cfg0 { hcPrimaryKey = Just pk }
  bracket (open cfg (root </> "lookup-world") schemaWithId) closeHosi $ \hl ->
    bracket (open cfg (root </> "cached-world") schemaWithId) closeHosi $ \hc -> do
      populate hl n
      populate hc n
      let keys = map keyAt [0 .. n - 1]
      ml <- lookupPrimaryIds hl (map VStr keys)
      mc <- lookupPrimaryIds hc (map VStr keys)
      let cachedIds = catMaybes mc
          lookupCount = length (catMaybes ml)
      when (lookupCount /= n || length cachedIds /= n) $
        ioError (userError "setup: not every public id resolved")

      -- Single-entity writes. The cached path includes only hits; its one-time fill is measured below.
      wl <- newIORef 0
      wc <- newIORef 0
      report "write one entity: resolve lookup every time" 5 100 $ do
        j <- atomicModifyIORef' wl (\x -> (x + 1, x))
        void (write hl [Create (Lookup "bench/uncached-id" (VStr (keyAt (j `mod` n)))) "bench/value" (Lit (VStr (T.pack ("x" ++ show j))))])
      report "write one entity: use cached internal id" 5 100 $ do
        j <- atomicModifyIORef' wc (\x -> (x + 1, x))
        void (write hc [Create (Id (cachedIds !! (j `mod` n))) "bench/value" (Lit (VStr (T.pack ("x" ++ show j))))])

      -- The same comparison spread over distinct entities, so lookup resolution cannot be trivially cached by the JVM.
      let keys100 = take 100 keys
          ids100 = take 100 cachedIds
      bw <- newIORef 0
      reportBatch "write batch of 100: resolve lookups every time" 20 $ do
        j <- atomicModifyIORef' bw (\x -> (x + 1, x))
        let v = VStr (T.pack ("batch" ++ show j))
        void (write hl [ Create (Lookup "bench/uncached-id" (VStr k)) "bench/value" (Lit v) | k <- keys100 ])
      reportBatch "write batch of 100: use cached internal ids" 20 $ do
        j <- atomicModifyIORef' bw (\x -> (x + 1, x))
        let v = VStr (T.pack ("batch" ++ show j))
        void (write hc [ Create (Id i) "bench/value" (Lit v) | i <- ids100 ])

      -- Reads: the same query that resolution makes, then the entity read, against the warm-cache direct read.
      rl <- newIORef 0
      rc <- newIORef 0
      report "read one entity: public id query every time" 10 100 $ do
        j <- atomicModifyIORef' rl (\x -> (x + 1, x))
        void (getEntitiesBy hl "bench/uncached-id" [VStr (keyAt (j `mod` n))])
      report "read one entity: use cached internal id" 10 100 $ do
        j <- atomicModifyIORef' rc (\x -> (x + 1, x))
        void (getEntities hc [cachedIds !! (j `mod` n)])
      reportBatch "read batch of 100: public id query every time" 30 $
        void (getEntitiesBy hl "bench/uncached-id" (map VStr keys100))
      reportBatch "read batch of 100: use cached internal ids" 30 $
        void (getEntities hc ids100)


createCost :: HosiConfig -> (HosiConfig -> FilePath -> Schema -> IO Hosi) -> Int -> FilePath -> IO ()
createCost cfg0 open n root = do
  putStrLn "\n== creating entities: id attribute and validation cost =="
  let plain = cfg0
      unchecked = cfg0
      checked = cfg0 { hcPrimaryKey = Just pk }
      noId i = [ Create (Tmp 1) "bench/value" (Lit (VStr (valueAt i))) ]
      withId i = [ Create (Tmp 1) "bench/public-id" (Lit (VStr (keyAt i)))
                 , Create (Tmp 1) "bench/value"     (Lit (VStr (valueAt i))) ]
  bracket (open plain (root </> "create-no-id") schemaNoId) closeHosi $ \h0 ->
    bracket (open unchecked (root </> "create-unchecked") schemaWithId) closeHosi $ \h1 ->
      bracket (open checked (root </> "create-checked") schemaWithId) closeHosi $ \h2 -> do
        c0 <- newIORef 0
        c1 <- newIORef 0
        c2 <- newIORef 0
        report "create one entity: no public-id attribute" 3 n $ do
          i <- atomicModifyIORef' c0 (\x -> (x + 1, x))
          void (write h0 (noId i))
        report "create one entity: write public id, validation off" 3 n $ do
          i <- atomicModifyIORef' c1 (\x -> (x + 1, x))
          void (write h1 (withId i))
        report "create one entity: write public id, validation on" 3 n $ do
          i <- atomicModifyIORef' c2 (\x -> (x + 1, x))
          void (write h2 (withId i))


-- ---------------------------------------------------------------------------
-- Datalevin's own lookup machinery: the same write as a numeric transaction, as a native lookup
-- ref, and as a transaction function whose query/index read happens inside the transaction.
-- These are khana-only numbers: hosigraph's event append is not in them.

datalevinInternal :: FilePath -> FilePath -> Int -> FilePath -> IO ()
datalevinInternal java jar n root = do
  putStrLn "\n== Datalevin-internal resolution (khana only, no hosigraph event write) =="
  bracket (newSidecar java jar) stopSidecar $ \sc -> do
    dir <- makeAbsolute (root </> "datalevin-internal")
    createDirectoryIfMissing True dir
    let run body dat = runBody sc dir body dat
        keys = map keyAt [0 .. n - 1]
        rows100 = take 100 keys
    -- Fill the store in batches of 100 entities, two facts each.
    forM_ [0, 100 .. n - 1] $ \start -> do
      let end = min (n - 1) (start + 99)
          forms = concat
            [ [ txAdd e "bench/public-id" (ednStr (keyAt (e - 2)))
              , txAdd e "bench/value" (ednStr (valueAt (e - 2))) ]
            | e <- [start + 2 .. end + 2] ]
      run "(transact-ack! c data) nil" (vecE forms)

    let tx = "(transact-ack! c data) nil"
        txfnColl = T.unwords
          [ "(let [rows data"
          , "      f (fn [db]"
          , "           (let [found (into {} (map (fn [[k e]] [k e])"
          , "                 (q '[:find ?k ?e :in $ [?k ...] :where [?e :bench/public-id ?k]] db (map first rows))))]"
          , "             (vec (mapcat (fn [[k x]] (if-let [e (get found k)] [[:db/add e :bench/value x]]"
          , "                                        (throw (ex-info \"missing public id\" {:key k})))) rows))))]"
          , "  (transact-ack! c [[:db.fn/call f]]) nil)" ]
        txfnIndex = T.unwords
          [ "(let [rows data"
          , "      f (fn [db]"
          , "           (vec (mapcat (fn [[k x]]"
          , "                          (if-let [e (some (fn [d] (:e d)) (datoms db :ave :bench/public-id k))]"
          , "                            [[:db/add e :bench/value x]]"
          , "                            (throw (ex-info \"missing public id\" {:key k})))) rows)))]"
          , "  (transact-ack! c [[:db.fn/call f]]) nil)" ]
        externalQ = "(q '[:find ?v ?e :in $ [?v ...] :where [?e :bench/public-id ?v]] @c data)"
        externalAve = "(let [db @c [a vs] data] (mapv (fn [v] (if-let [x (first (datoms db :ave a v))] [v (:e x)] [v nil])) vs))"

    jc <- newIORef 0
    let nextBatch = atomicModifyIORef' jc (\x -> (x + 1, x))
        batchValues j = ("batch" ++ show j, rows100)
        numericFor j = vecE [ txAdd (i + 2) "bench/value" (ednStr (T.pack (fst (batchValues j)))) | i <- [0 .. 99] ]
        nativeFor j = vecE [ txAddRef k "bench/value" (ednStr (T.pack (fst (batchValues j)))) | k <- rows100 ]
        rowsFor j = vecE [ "[" <> ednStr k <> " " <> ednStr (T.pack (fst (batchValues j))) <> "]" | k <- rows100 ]
        oneFor j = ("one" ++ show j, keyAt (j `mod` n))
        numeric1 j = vecE [txAdd (2 + (j `mod` n)) "bench/value" (ednStr (T.pack (fst (oneFor j))))]
        native1 j = vecE [txAddRef (snd (oneFor j)) "bench/value" (ednStr (T.pack (fst (oneFor j))))]
        rows1 j = vecE ["[" <> ednStr (snd (oneFor j)) <> " " <> ednStr (T.pack (fst (oneFor j))) <> "]"]
        lookupData ks = "[" <> ednKw "bench/public-id" <> " [" <> T.unwords (map ednStr ks) <> "]]"
    reportBatch "khana batch of 100: numeric internal ids" 30 $ do
      j <- nextBatch
      run tx (numericFor j)
    reportBatch "khana batch of 100: native lookup refs" 30 $ do
      j <- nextBatch
      run tx (nativeFor j)
    reportBatch "khana batch of 100: txfn collection query inside" 30 $ do
      j <- nextBatch
      run txfnColl (rowsFor j)
    reportBatch "khana batch of 100: txfn AVE index lookup inside" 30 $ do
      j <- nextBatch
      run txfnIndex (rowsFor j)
    reportBatch "khana batch of 100: external query roundtrip + numeric tx" 30 $ do
      j <- nextBatch
      run externalQ (vecE (map ednStr rows100))
      run tx (numericFor j)
    reportBatch "khana batch of 100: external AVE roundtrip + numeric tx" 30 $ do
      j <- nextBatch
      run externalAve (lookupData rows100)
      run tx (numericFor j)

    report "khana one entity: numeric internal id" 5 100 $ do
      j <- nextBatch
      run tx (numeric1 j)
    report "khana one entity: native lookup ref" 5 100 $ do
      j <- nextBatch
      run tx (native1 j)
    report "khana one entity: txfn collection query inside" 5 100 $ do
      j <- nextBatch
      run txfnColl (rows1 j)
    report "khana one entity: txfn AVE index lookup inside" 5 100 $ do
      j <- nextBatch
      run txfnIndex (rows1 j)
    report "khana one entity: external query roundtrip + numeric tx" 5 100 $ do
      j <- nextBatch
      run externalQ (vecE [ednStr (snd (oneFor j))])
      run tx (numeric1 j)
    report "khana one entity: external AVE roundtrip + numeric tx" 5 100 $ do
      j <- nextBatch
      run externalAve (lookupData [snd (oneFor j)])
      run tx (numeric1 j)

vecE :: [T.Text] -> T.Text
vecE xs = "[" <> T.unwords xs <> "]"

txAdd :: Int -> T.Text -> T.Text -> T.Text
txAdd e a v = "[:db/add " <> T.pack (show e) <> " :" <> a <> " " <> v <> "]"

txAddRef :: T.Text -> T.Text -> T.Text -> T.Text
txAddRef k a v = "[:db/add [:bench/public-id " <> ednStr k <> "] :" <> a <> " " <> v <> "]"

runBody :: Sidecar -> FilePath -> T.Text -> T.Text -> IO ()
runBody sc dir body dat = do
  let schemaText = schemaEdn schemaWithId
      req = "{:dir " <> ednStr (T.pack dir) <> " :schema " <> ednStr schemaText
            <> " :opts {:wal? true :wal-durability-profile :relaxed}"
            <> " :body " <> ednStr body <> " :data " <> dat <> " :cache true}"
  line <- sidecarRequest sc req
  unless (T.isPrefixOf "{:ok" line) $
    ioError (userError ("datalevin-internal benchmark failed: " ++ T.unpack (T.take 500 line)))
