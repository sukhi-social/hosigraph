-- | Haskell keeps the facts (a Map), sara decides (Rules, generated from hosi/impl/cell.sara).
-- Random logs: what that says has to be what folding the events one at a time says (spec/Hosigraph, Spec.step),
-- in whatever order and pieces the events are taken.
module Main (main) where

import           Control.Concurrent
import           Control.Exception (evaluate)
import           Control.Monad (forM, unless)
import           Data.Bits (shiftL, shiftR, xor)

import           Data.List (foldl', sortOn)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           GHC.Clock (getMonotonicTimeNSec)
import           System.Exit (die)

import qualified Fold as F
import qualified Rules as R

type Fact = (Integer, Integer, Integer)
data Op = Create Fact | Delete Fact deriving Show
type Lww = M.Map Fact (Integer, Integer)
type First = M.Map Integer (Integer, Integer)

ok :: Either R.SaraError Integer -> Integer
ok = either (error . show) id

yes :: Either R.SaraError Integer -> Bool
yes = (== 1) . ok

many :: Integer -> Bool
many a = a >= 2

cellOf :: Integer -> Op -> Lww
cellOf n (Create f) = M.singleton f (ok (R.createStamp n), n)
cellOf n (Delete f) = M.singleton f (ok (R.deleteStamp n), 0)

join :: Lww -> Lww -> Lww
join = M.unionWith (\(s, c) (s', c') -> (ok (R.joinPart s s'), ok (R.joinPart c c')))

facts :: Lww -> S.Set Fact
facts st = S.fromList [ f | (f@(e, a, _), (stamp, created)) <- M.toList st, holds e a stamp created ]
  where
    newest = M.fromListWith max [ ((e, a), c) | ((e, a, _), (_, c)) <- M.toList st ]
    holds e a stamp created
      | many a    = yes (R.holdsMany stamp)
      | otherwise = yes (R.holdsOne stamp created (newest M.! (e, a)))

-- | Who first claimed each public id (attribute 0).
claim :: Integer -> Op -> First
claim n (Create (e, 0, v)) = M.singleton v (n, e)
claim _ _                  = M.empty

first :: First -> First -> First
first = M.unionWith (\x@(s, e) y@(s', e') -> if yes (R.keepsLeft s e s' e') then x else y)

-- the reference: Spec.step, one event at a time
step :: S.Set Fact -> Op -> S.Set Fact
step held (Create f@(e, a, _))
  | many a    = S.insert f held
  | otherwise = S.insert f (S.filter (\(e', a', _) -> (e', a') /= (e, a)) held)
step held (Delete f) = S.delete f held

refClaims :: [(Integer, Op)] -> First
refClaims ops = foldl' (\m (n, o) -> case o of Create (e, 0, v) -> M.insertWith (\_ old -> old) v (n, e) m; _ -> m) M.empty ops

-- xorshift
randoms :: Word -> [Word]
randoms = tail . iterate (\x0 -> let x1 = x0 `xor` shiftL x0 13; x2 = x1 `xor` shiftR x1 7 in x2 `xor` shiftL x2 17)

logOf :: Word -> [(Integer, Op)]
logOf seed = zip [1 ..] (take len (go (drop 1 rs)))
  where
    rs = randoms (seed * 2654435761 + 1)
    len = 1 + fromIntegral (head rs `mod` 60)
    go (a : b : c : d : rest) =
      (if d `mod` 4 == 0 then Delete else Create) (pick a 4, pick b 4, pick c 4) : go rest
    go _ = []
    pick x n = fromIntegral ((x `shiftR` 11) `mod` n)

check :: Word -> Maybe String
check seed
  | facts whole /= spec            = Just ("in order: seed " ++ show seed)
  | facts shuffled /= spec         = Just ("shuffled and chunked: seed " ++ show seed)
  | facts (join whole whole) /= spec = Just ("taken twice: seed " ++ show seed)
  | claims ops /= refClaims ops    = Just ("first claim: seed " ++ show seed)
  | claims mixed /= refClaims ops  = Just ("first claim, shuffled: seed " ++ show seed)
  | otherwise                      = Nothing
  where
    ops = logOf seed
    spec = foldl' step S.empty (map snd ops)
    fold = foldl' (\st (n, o) -> join st (cellOf n o)) M.empty
    mixed = map snd (sortOn fst (zip (randoms (seed + 99)) ops))
    whole = fold ops
    shuffled = foldr (join . fold) M.empty (chunks mixed)
    chunks [] = []
    chunks xs = take 7 xs : chunks (drop 7 xs)
    claims = foldl' (\m (n, o) -> first m (claim n o)) M.empty

-- | The whole log folded inside sara (FoldLog.sara): both the LWW khana and the spec's own fold.
checkWhole :: Word -> Maybe String
checkWhole seed
  | run F.foldLww /= spec  = Just ("whole log, LWW: seed " ++ show seed)
  | run F.foldStep /= spec = Just ("whole log, spec: seed " ++ show seed)
  | otherwise              = Nothing
  where
    ops = map snd (logOf seed)
    spec = foldl' step S.empty ops
    run f = either (error . show) S.fromList (f (map wire ops))
    wire (Create (e, a, v)) = (1, e, a, v)
    wire (Delete (e, a, v)) = (2, e, a, v)

wholeTimed :: Int -> IO ()
wholeTimed n = do
  let rs = randoms 12345
      evs = take n [ (1, fromIntegral (a `mod` 20000), fromIntegral (b `mod` 8), fromIntegral (a `mod` 97))
                   | (a, b) <- zip rs (drop 7 rs) ] :: [(Integer, Integer, Integer, Integer)]
  _ <- evaluate (length (show (take 1 evs)) + length evs)
  t0 <- getMonotonicTimeNSec
  held <- evaluate (either (error . show) length (F.foldLww evs))
  t1 <- getMonotonicTimeNSec
  putStrLn ("sara foldLww, " ++ show n ++ " events: " ++ show (fromIntegral (t1 - t0) / 1e6 :: Double)
            ++ " ms (" ++ show held ++ " facts)")

timed :: String -> Int -> (Integer -> Integer) -> IO ()
timed name n f = do
  t0 <- getMonotonicTimeNSec
  _ <- evaluate (foldl' (\acc i -> acc + f i) 0 [1 .. fromIntegral n])
  t1 <- getMonotonicTimeNSec
  putStrLn (name ++ ": " ++ show (fromIntegral (t1 - t0) / fromIntegral n :: Double) ++ " ns a call")

main :: IO ()
main = do
  let seeds = [1 .. 20000]
      wrong = [ w | Just w <- map check seeds ]
  unless (null wrong) $ die (unlines (take 5 wrong))
  putStrLn (show (length seeds) ++ " logs (" ++ show (sum (map (length . logOf) seeds)) ++ " events): the same as the spec's fold")

  let wholeWrong = [ w | Just w <- map checkWhole seeds ]
  unless (null wholeWrong) $ die (unlines (take 5 wholeWrong))
  wholeLeaks <- F.saraLeaks
  unless (wholeLeaks == 0) $ die ("values left alive (whole log): " ++ show wholeLeaks)
  putStrLn "the same logs folded inside sara: the same facts"

  -- the earlier of two claims: a log never has one seq twice, so ties are asked for here (Spec's pick: the
  -- smaller (seq, entity))
  let small = [0 .. 3] :: [Integer]
      badPick = [ (s, e, s', e') | s <- small, e <- small, s' <- small, e' <- small
                                 , yes (R.keepsLeft s e s' e') /= ((s, e) <= (s', e')) ]
  unless (null badPick) $ die ("keepsLeft: " ++ show (take 3 badPick))
  putStrLn "first claim, ties too: as pick says"

  -- eight threads at once
  done <- forM [1 .. 8] $ \t -> do
    v <- newEmptyMVar
    _ <- forkIO (evaluate (all (\i -> ok (R.joinPart i (i + t)) == i + t) [1 .. 100000]) >>= putMVar v)
    pure v
  fine <- mapM takeMVar done
  unless (and fine) $ die "threads: a wrong answer"
  leaks <- R.saraLeaks
  unless (leaks == 0) $ die ("values left alive: " ++ show leaks)
  putStrLn "8 threads: right answers, nothing left alive"

  timed "sara joinPart   " 1000000 (\i -> ok (R.joinPart i 500000))
  timed "Haskell max     " 1000000 (\i -> max i 500000)
  mapM_ wholeTimed [1000, 10000, 100000]
