-- SPDX-License-Identifier: BlueOak-1.0.0
{-# LANGUAGE OverloadedStrings #-}
-- What khana-rkt's reader places give KhanaRacket: the same reads from T Haskell threads at once, with every read on
-- Racket's own thread (0 readers) and with queries handed to the readers (4), over one world.  Two kinds of read: a
-- point read (an entity, then a query of two clauses on a unique value), and a heavy query (a join over every entity).
--
--   cabal run -f khana-racket hosigraph-bench-rkt-reads -- KHANA_RKT_DIR [RACKET_PREFIX] [ENTITIES] [READS]
--
-- KHANA_RKT_DIR is legacy/khana-rkt/ (its store built, its door compiled); RACKET_PREFIX the Racket whose libracketcs this
-- was linked with (left out: Ubuntu's package).  Run it with +RTS -N so that the Haskell threads are on cores of
-- their own.
module Main (main) where

import           Control.Concurrent (forkFinally)
import           Control.Concurrent.MVar
import           Control.Exception (SomeException, bracket, throwIO)
import           Control.Monad
import qualified Data.Map.Strict as M
import qualified Data.Text as T
import           GHC.Clock (getMonotonicTime)
import           System.Directory
import           System.Environment (getArgs)
import           System.FilePath ((</>))
import           System.IO
import           System.IO.Error (catchIOError)
import           Text.Printf (printf)

import           Hosigraph.Internal.Raw
import           Takka.Types

main :: IO ()
main = do
  hSetBuffering stdout LineBuffering
  args <- getArgs
  (dir, prefix, rest) <- case args of
    (d : p : r) | not (all (`elem` ['0' .. '9']) p) -> pure (d, Just p, r)
    (d : r) -> pure (d, Nothing, r)
    _ -> ioError (userError "usage: hosigraph-bench-rkt-reads KHANA_RKT_DIR [RACKET_PREFIX] [ENTITIES] [READS]")
  let n = case rest of (x : _) -> read x; _ -> 2000 :: Int
      reads = case rest of (_ : y : _) -> read y; _ -> 4000 :: Int
      heavies = max 8 (reads `div` 50)
      paths = maybe (racketPathsUnder dir) (\p -> racketPathsIn p dir) prefix
      sch = M.fromList [ ("p/name", AttrSchema TString One UniqueIdentity [] False), ("p/n", AttrSchema TLong One NotUnique [] False)
                       , ("p/f", AttrSchema TRef One NotUnique [] False) ]
  tmp <- getTemporaryDirectory
  bracket (freshDir tmp) removePathForcibly $ \root -> do
    printf "%d entities; %d point reads, %d heavy queries, shared among the threads\n" n reads heavies
    printf "%-6s %-8s %8s %10s %12s\n" ("read" :: String) ("readers" :: String) ("threads" :: String) ("reads/s" :: String) ("us/read" :: String)
    forM_ [0, 4] $ \readers -> do
      let cfg = defaultConfig { hcKhanaBackend = KhanaRacket paths { rpReaders = readers }, hcSync = False }
          world = root </> ("r" ++ show readers)
      bracket (openHosiWith cfg world sch) closeHosi $ \h -> do
        ids <- forM [1 .. n] $ \i -> do
          w <- write h [Create (Tmp 1) "p/name" (Lit (VStr (T.pack ("p" ++ show i)))), Create (Tmp 1) "p/n" (Lit (VInt (fromIntegral i)))]
          pure (wrTemps w M.! 1, i)
        -- each entity points at another, for the join
        forM_ (zip ids (drop 7 (cycle ids))) $ \((e, _), (f, _)) -> write h [Create (Id e) "p/f" (RefTo (Id f))]
        let point k = do
              let (e, i) = ids !! (k `mod` n)
              _ <- getEntities h [e]
              _ <- query h "[:find ?n :in $ ?name :where [?e :p/name ?name] [?e :p/n ?n]]" [InScalar (VStr (T.pack ("p" ++ show i)))]
              pure ()
            heavy k = void (query h "[:find (count ?e) :in $ ?lo :where [?e :p/n ?n] [(> ?n ?lo)] [?e :p/f ?f] [?f :p/n ?m] [(< ?m ?n)]]"
                                    [InScalar (VInt (fromIntegral (k `mod` 500)))])
            run what one count = forM_ [1, 4, 8 :: Int] $ \threads -> do
              t0 <- getMonotonicTime
              dones <- forM [0 .. threads - 1] $ \t -> do
                v <- newEmptyMVar
                _ <- forkFinally (mapM_ one [k | k <- [0 .. count - 1], k `mod` threads == t]) (putMVar v)
                pure v
              rs <- mapM takeMVar dones
              case [e | Left e <- rs] of
                (e : _) -> throwIO (e :: SomeException)
                [] -> pure ()
              t1 <- getMonotonicTime
              let s = t1 - t0
              printf "%-6s %-8d %8d %10.0f %12.1f\n" (what :: String) readers threads (fromIntegral count / s) (s * 1e6 / fromIntegral count)
        mapM_ point [0 .. 49 :: Int] >> mapM_ heavy [0 .. 7 :: Int]        -- the readers started, and warm
        run "point" point reads
        run "heavy" heavy heavies

-- a directory of this run's own, under tmp
freshDir :: FilePath -> IO FilePath
freshDir tmp = go (0 :: Int)
  where
    go n = do
      let d = tmp </> ("hosigraph-bench-rkt-reads-" ++ show n)
      made <- (createDirectory d >> pure True) `catchIOError` (\_ -> pure False)
      if made then pure d else if n > 10000 then ioError (userError "no scratch directory") else go (n + 1)
