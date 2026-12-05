module Main (main) where

import Control.Exception (SomeException, evaluate, try)
import Control.Monad (forM, unless)
import Control.Monad.State.Strict (runState)
import Data.Complex (realPart, imagPart)
import Data.List (isPrefixOf, sort)
import Data.IORef (IORef, newIORef, readIORef, writeIORef)
import qualified Data.Map as Map
import System.Directory (listDirectory)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.Timeout (timeout)

import qualified Feynman.Frontend.OpenQASM3.Chatty as Chatty
import qualified Feynman.Frontend.OpenQASM3.Parser as Parser
import qualified Feynman.Algebra.Pathsum.Balanced as PS
import Feynman.Algebra.Pathsum.Balanced (outDeg, outVals)
import Feynman.Frontend.OpenQASM3.Core (translateProg)
import Feynman.Frontend.OpenQASM3.TypeCheck (tcQasm)
import Feynman.Frontend.OpenQASM3.SymExec

-- Force strings completely: simulation is lazy, so evaluating only runState or
-- a Value constructor can incorrectly report success before a runtime exception.
forceText :: String -> IO String
forceText s = evaluate (length s) >> return s

protectAs :: IO String -> IO String -> IO String
protectAs kind action = do
  outcome <- try (timeout (5 * 1000000) action) :: IO (Either SomeException (Maybe String))
  category <- kind
  return $ case outcome of
    Right Nothing -> "TIMEOUT"
    Left e -> category ++ " " ++ takeWhile (/= '\n') (show e)
    Right (Just s) -> s

observe :: Value -> [String] -> Bool
observe value spec = case (value, spec) of
  (VInt n, ["integer", expected]) -> concretize n == Just (read expected)
  (VUInt n, ["integer", expected]) -> concretize n == Just (read expected)
  (VBool b, ["bool", expected]) -> concretize b == Just (expected == "true")
  -- A bit index and scalar bit use different runtime constructors at present.
  (VUInt n, ["bool", expected]) -> concretize n == Just (if expected == "true" then 1 else 0)
  (VFloat x, ["float", expected]) -> near x (read expected)
  (VCmplx z, ["complex", re, im]) -> near (realPart z) (read re) && near (imagPart z) (read im)
  _ -> False
  where near x y = abs (x-y) <= 1e-10 * max 1 (abs y)

-- For selected reset-initialized quantum fixtures, exact summation distinguishes
-- a constrained symbolic result from an actually wrong probability. Use a valid
-- all-zero initial density matrix for any remaining allocation free variables.
-- Reject inconsistent output headers: the heap-dimension fix is now required,
-- rather than repaired in the oracle.
observeDensity :: SimEnv -> Value -> [String] -> Maybe Bool
observeDensity env (VBool b) ["bool", expected] = Just $ outDeg heap == length outputs && even (outDeg heap)
  && correct == 1 && wrong == 0
  where
    heap = qheap env
    outputs = outVals heap
    bitPoly = either (\v -> if v then 1 else 0) id b
    joint = heap { outDeg = outDeg heap + 1, outVals = outputs ++ [bitPoly] }
    closed = foldr (\v ps -> PS.substitute [PS.FVar v] 0 ps) joint (PS.freeVars joint)
    distribution = PS.simulate closed []
    diagonal [] = True
    diagonal (x:y:xs) = x == y && diagonal xs
    diagonal _ = False
    mass wanted = sum [weight | (row, weight) <- Map.toList distribution,
                       diagonal (init row), last row == wanted]
    correct = mass (if expected == "true" then 1 else 0)
    wrong = mass (if expected == "true" then 0 else 1)
observeDensity _ _ _ = Nothing

runFile :: IORef String -> FilePath -> IO String
runFile phase file = do
  src <- readFile file
  case Parser.parseString src of
    Chatty.Failure _ err -> forceText $ "FRONTEND parse: " ++ err
    Chatty.Value _ syntax -> case translateProg syntax of
      Left err -> forceText $ "FRONTEND translation: " ++ show err
      Right core -> case tcQasm core of
        Left errs -> forceText $ "FRONTEND typecheck: " ++ show errs
        Right prog -> do
          -- Separate frontend failures (including frontend exceptions) from
          -- executor failures; no ill-typed AST is passed to the executor.
          _ <- evaluate (length (show prog))
          writeIORef phase "CRASH"
          do
            let (_, env) = runState (simProg prog) initEnv
                store = Map.unions (globals env : active env)
                expectations = [drop 2 (words line) | line <- lines src, "// expect " `isPrefixOf` line]
                check (name:spec) = case Map.lookup name store of
                  Nothing -> [name ++ ": missing binding"]
                  Just binding -> if checkValue (boundVal binding) spec then [] else
                    [name ++ ": expected " ++ unwords spec ++ ", got " ++ show (boundVal binding)]
                check [] = ["empty expectation"]
                checkValue val spec = case if "// exact-density-oracle" `elem` lines src
                  then observeDensity env val spec else Nothing of
                    Just answer -> answer
                    Nothing -> observe val spec
                heap = qheap env
                heapFailures = ["heap dimension disagrees with output count" |
                  "// heap-consistent" `elem` lines src,
                  outDeg heap /= length (outVals heap) || odd (outDeg heap)]
                failures = concatMap check expectations ++ heapFailures
            -- Force the entire environment, even in success-only programs.
            _ <- forceText (show env)
            forceText $ if null failures then "PASS" else "WRONG " ++ unwords failures

main :: IO ()
main = do
  args <- getArgs
  let directory = "tests/symexec/programs"
  allFiles <- sort <$> listDirectory directory
  let files = filter (\f -> ".qasm" == reverse (take 5 (reverse f))) allFiles
      selected = if null (filter (/= "--inventory") args) then files
                 else filter (\f -> any (`isPrefixOf` f) (filter (/= "--inventory") args)) files
  unless (not (null selected)) $ fail "No matching programs"
  results <- forM selected $ \file -> do
    phase <- newIORef "FRONTEND exception:"
    result <- protectAs (readIORef phase) (runFile phase (directory ++ "/" ++ file))
    putStrLn $ file ++ "\t" ++ result
    return result
  let count category = length $ filter (isPrefixOf category) results
  putStrLn $ unwords [category ++ "=" ++ show (count category) |
                      category <- ["PASS", "WRONG", "CRASH", "FRONTEND", "TIMEOUT"]]
  unless ("--inventory" `elem` args || all (== "PASS") results) exitFailure
