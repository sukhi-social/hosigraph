-- SaraCarry.hs -- sara2c --lib が carry.sara から生成した Haskell の束縛
-- ビルド: ghc -optc-std=c2x SaraCarry.hs SaraCarry_sara.c(C のほうは C23 のコンパイラが要る)
{-# LANGUAGE ForeignFunctionInterface #-}
module SaraCarry
  ( SaraError (..)
  , carryKeep
  , saraLeaks
  ) where

import Prelude ()
import qualified Prelude as P
import qualified Data.Int as I
import qualified Data.Word as W
import qualified Foreign as F
import qualified Foreign.C.String as CS
import qualified Foreign.C.Types as CT
import qualified GHC.Foreign as GF
import qualified GHC.IO.Encoding as E
import qualified System.IO.Unsafe as U

-- | sara の実行時エラー。メッセージは、インタプリタ(isara)の「実行時エラー: 」のあとと同じ文面
newtype SaraError = SaraError P.String
  deriving (P.Eq, P.Show)

-- 呼び出して、結果かエラーを読む。C の関数は、どのスレッドからでも同時に呼べる
sara'call :: (CS.CString -> CT.CSize -> P.IO CT.CInt) -> P.IO a -> P.IO (P.Either SaraError a)
sara'call f result =
  F.allocaBytes 512 P.$ \err -> do
    r <- f err 512
    if r P.== 0
      then P.fmap P.Right result
      else P.fmap (\m -> P.Left (SaraError m)) (GF.peekCString E.utf8 err)

-- 結果が Int64 の関数
sara'callInt64 :: (F.Ptr I.Int64 -> CS.CString -> CT.CSize -> P.IO CT.CInt) -> P.IO (P.Either SaraError I.Int64)
sara'callInt64 f = F.alloca P.$ \out -> sara'call (f out) (F.peek out)

-- 結果が Int(上限なし)の関数。桁数が 0 なら値そのもの、でなければ 2^32 進の桁(C が malloc したので free する)
sara'callInteger
  :: (F.Ptr I.Int64 -> F.Ptr I.Int32 -> F.Ptr (F.Ptr W.Word32) -> CS.CString -> CT.CSize -> P.IO CT.CInt)
  -> P.IO (P.Either SaraError P.Integer)
sara'callInteger f =
  F.alloca P.$ \out -> F.alloca P.$ \outN -> F.alloca P.$ \outL ->
    sara'call (f out outN outL) (do
      n <- F.peek outN
      if n P.== 0
        then P.fmap P.toInteger (F.peek out)
        else do
          p <- F.peek outL
          ws <- F.peekArray (P.fromIntegral (P.abs n)) p
          F.free p
          let m = P.foldr (\w acc -> P.toInteger w P.+ F.shiftL acc 32) 0 ws
          P.return (if n P.< 0 then P.negate m else m))

-- Int(上限なし)の引数を渡す。int64 に入れば値そのもの、でなければ絶対値の 2^32 進の桁(下の桁から)
sara'withInteger :: P.Integer -> (I.Int64 -> I.Int32 -> F.Ptr W.Word32 -> P.IO a) -> P.IO a
sara'withInteger x k
  | x P.>= P.toInteger (P.minBound :: I.Int64) P.&& x P.<= P.toInteger (P.maxBound :: I.Int64) =
      k (P.fromInteger x) 0 F.nullPtr
  | P.otherwise =
      F.withArrayLen (limbs (P.abs x)) P.$ \n p ->
        k 0 (if x P.< 0 then P.negate (P.fromIntegral n) else P.fromIntegral n) p
  where
    limbs :: P.Integer -> [W.Word32]
    limbs 0 = []
    limbs m = P.fromInteger (m F..&. 0xFFFFFFFF) : limbs (F.shiftR m 32)

-- 組やリストは、Int64 の列に平らに並べて渡す(C の側の宣言を参照)
foreign import ccall unsafe "SaraCarry_free"
  sara'free :: F.Ptr I.Int64 -> P.IO ()

sara'callL :: (F.Ptr I.Int64 -> CT.CSize -> F.Ptr (F.Ptr I.Int64) -> F.Ptr CT.CSize -> CS.CString -> CT.CSize -> P.IO CT.CInt)
  -> [I.Int64] -> ([I.Int64] -> (a, [I.Int64])) -> P.IO (P.Either SaraError a)
sara'callL f ws get =
  F.withArrayLen ws P.$ \n inp ->
    F.alloca P.$ \out -> F.alloca P.$ \len ->
      sara'call (f inp (P.fromIntegral n) out len) (do
        p <- F.peek out
        k <- F.peek len
        xs <- F.peekArray (P.fromIntegral k) p
        P.length xs `P.seq` sara'free p
        P.return (P.fst (get xs)))

sara'getI :: [I.Int64] -> (I.Int64, [I.Int64])
sara'getI (x : r) = (x, r)
sara'getI [] = P.error "sara: a short result"

sara'getL :: ([I.Int64] -> (a, [I.Int64])) -> [I.Int64] -> ([a], [I.Int64])
sara'getL g ws = case sara'getI ws of
  (n, r) -> sara'many n [] r
  where
    sara'many 0 done r = (P.reverse done, r)
    sara'many k done r = case g r of (x, r') -> sara'many (k P.- 1) (x : done) r'

-- Int(上限なし)は、桁数のあとに、値か桁
sara'putInteger :: P.Integer -> [I.Int64] -> [I.Int64]
sara'putInteger x rest
  | x P.>= P.toInteger (P.minBound :: I.Int64) P.&& x P.<= P.toInteger (P.maxBound :: I.Int64) =
      0 : P.fromInteger x : rest
  | P.otherwise =
      let ws = limbs (P.abs x)
          n = P.fromIntegral (P.length ws)
      in (if x P.< 0 then P.negate n else n) : ws P.++ rest
  where
    limbs :: P.Integer -> [I.Int64]
    limbs 0 = []
    limbs m = P.fromInteger (m F..&. 0xFFFFFFFF) : limbs (F.shiftR m 32)

sara'getInteger :: [I.Int64] -> (P.Integer, [I.Int64])
sara'getInteger ws = case sara'getI ws of
  (0, r) -> case sara'getI r of (v, r') -> (P.toInteger v, r')
  (n, r) -> case P.splitAt (P.fromIntegral (P.abs n)) r of
    (ls, r') ->
      let m = P.foldr (\w acc -> P.toInteger w P.+ F.shiftL acc 32) 0 ls
      in (if n P.< 0 then P.negate m else m, r')

foreign import ccall safe "SaraCarry_carryKeep"
  sara'ffi'1 :: F.Ptr I.Int64 -> CT.CSize -> F.Ptr (F.Ptr I.Int64) -> F.Ptr CT.CSize -> CS.CString -> CT.CSize -> P.IO CT.CInt

-- | carryKeep : (Int | Int | Int | Int)* => Int*
carryKeep :: [(P.Integer, P.Integer, P.Integer, P.Integer)] -> P.Either SaraError [P.Integer]
carryKeep a1 = U.unsafePerformIO (sara'callL sara'ffi'1 ((\k -> P.fromIntegral (P.length a1) : P.foldr (\x1 -> (\k -> case x1 of (y2, y3, y4, y5) -> (sara'putInteger y2) P.$ (sara'putInteger y3) P.$ (sara'putInteger y4) P.$ (sara'putInteger y5) P.$ k)) k a1) ([])) (sara'getL sara'getInteger))

-- | 試験用: 呼び出しの終わりに残っていた値の数(参照カウントの漏れ)。いつも 0 のはず
foreign import ccall unsafe "SaraCarry_leaks"
  saraLeaks :: P.IO W.Word64
