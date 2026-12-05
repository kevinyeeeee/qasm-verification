-- Diagnostic for benchmarks/pldi/qft.qasm. Does not modify the program or engine.
-- Run from the repository root with cabal exec -- runghc -package=Feynman.
module Main where
import Control.Monad
import Control.Monad.State.Strict
import Data.Bits
import Data.Complex
import Data.List (intercalate, isPrefixOf)
import qualified Data.Map as M
import qualified Feynman.Frontend.OpenQASM3.Chatty as C
import qualified Feynman.Frontend.OpenQASM3.Parser as P
import qualified Feynman.Frontend.OpenQASM3.Core as Q
import qualified Feynman.Frontend.OpenQASM3.TypeCheck as T
import qualified Feynman.Frontend.OpenQASM3.SymExec as S
import qualified Feynman.Algebra.Pathsum.Balanced as B
import qualified Feynman.Algebra.Polynomial.Univariate as U
import Feynman.Algebra.Base
import Feynman.Algebra.Polynomial.Multilinear (constant)

parse src = case P.parseString src of
 C.Failure _ e -> error e
 C.Value _ ast -> case Q.translateProg ast of
  Left e -> error (show e)
  Right p -> case T.tcQasm p of
   Left e -> error (show e)
   Right p -> p

interleave a b = let ps = a <> b; n = B.outDeg a in
 ps { B.outVals = concat [[B.outVals ps !! i, B.outVals ps !! (n+i)] | i <- [0..n-1]] }

extract (Q.Prog _ stmts) = go stmts where
 go (Q.SDeclare _ d:rest) = S.simDecl d >> go rest
 go (Q.SAnnotated _ [Q.Triple [(_,pre)] [(_,post)] _] (Q.SDeclare _ (Q.DDef _ params _ body)):_) = do
  S.openProcScope
  forM_ params $ \(id,ty) -> do
    ty' <- S.evalType ty
    val <- S.initializeVar id ty'
    S.declare False id ty' val
  ket <- S.specToPS pre
  bra <- S.primeGhosts ket
  modify $ \env -> env { S.qheap = interleave ket bra }
  _ <- S.simStmt 1 body
  actual <- gets S.qheap
  postKet <- S.specToPS post
  postBra <- S.primeGhosts postKet
  let n = B.outDeg postKet
      raw = interleave postKet postBra
      normalized = postKet { B.sde = n }
  normalizedBra <- S.primeGhosts normalized
  let corrected = interleave normalized (B.conjugate normalizedBra)
  return (actual, raw, corrected)
 go xs = error (show xs)

replace old new src = unlines [if old `isPrefixOf` dropWhile (==' ') l
 then takeWhile (==' ') l ++ new ++ drop (length old) (dropWhile (==' ') l)
 else l | l <- lines src]

bitValue row = sum [if b == 1 then bit i else 0 | (i,b) <- zip [0..] row] :: Int
main = do
 src <- readFile "benchmarks/pldi/qft.qasm"
 putStrLn $ "uglyequiv identity vs Z = " ++ show (fst $ B.uglyequiv (B.identity 1 :: B.Pathsum DMod2) B.zgate)
 putStrLn $ "printed phase gate(pi/8): " ++ show (B.rzgate (fromDyadic $ dyadic 1 3) :: B.Pathsum DMod2)
 writeFile "/tmp/qft-debug.csv" "n,variant,input,bra,output,dual,re,im\n"
 forM_ [2,3,4] $ \n -> do
  let sized = replace "const uint n = " ("const uint n = " ++ show n ++ "; // ") src
      cp = replace "crz(" "ctrl(2) @ gphase(" sized
  ((actual,raw,corrected),_) <- runStateT (extract $ parse sized) S.initEnv
  ((cpActual,_,_),_) <- runStateT (extract $ parse cp) S.initEnv
  let pairs = (if n == 2 then [(a,b) | a <- [0..3], b <- [0..3]] else [(0,0),(1,1),(0,1)]) :: [(Int,Int)]
  forM_ [("crz",actual),("cp",cpActual),("spec-raw",raw),("spec-fixed",corrected)] $ \(tag,ps) ->
   forM_ pairs $ \(a,b) -> do
    let inputs = [(S.index "q" (toInteger i), if testBit a i then 1 else 0) | i <- [0..n-1]] ++
                 [(S.index "q" (toInteger i) ++ "'", if testBit b i then 1 else 0) | i <- [0..n-1]]
        closed = foldr (\(v,x) p -> B.substitute [B.FVar v] (constant x) p) ps inputs
        dist = B.simulate closed []
        entry (row,coeff) = let { z = U.evaluate coeff :: Complex Double
                               ; r = bitValue [x | (i,x) <- zip [0..] row, even i]
                               ; s = bitValue [x | (i,x) <- zip [0..] row, odd i] }
                           in intercalate "," [show n,tag,show a,show b,show r,show s,show (realPart z),show (imagPart z)]
    appendFile "/tmp/qft-debug.csv" $ unlines (map entry $ M.toList dist)
  putStrLn $ "completed n=" ++ show n
