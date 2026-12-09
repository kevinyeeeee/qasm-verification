module Main (main) where

import Control.Exception (SomeException, evaluate, try)
import Control.Monad (forM, unless)
import Control.Monad.State.Strict (runStateT)
import Data.List (isPrefixOf, sort)
import System.Directory (listDirectory)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.FilePath ((</>), takeExtension)
import System.IO (BufferMode(LineBuffering), hSetBuffering, stdout)
import System.Timeout (timeout)

import Feynman.Algebra.Pathsum.Balanced (predicate)
import qualified Feynman.Frontend.OpenQASM3.Chatty as Chatty
import Feynman.Frontend.OpenQASM3.Core
import qualified Feynman.Frontend.OpenQASM3.Parser as Parser
import qualified Feynman.Frontend.OpenQASM3.SymExec as Sim
import Feynman.Frontend.OpenQASM3.TypeCheck (tcQasm)

-- Check actual verdicts: simqasm's exit code does not reflect assertion failure,
-- and tcqasm ignores ordinary inline assertions.
runFile :: FilePath -> IO Int
runFile file = do
  src <- readFile file
  expected <- mapM expectation [words line | line <- lines src,
                                "// expect-assert " `isPrefixOf` line]
  unless (not $ null expected) $ fail "no assertion expectations"
  typed <- case Parser.parseString src of
    Chatty.Failure _ err -> fail $ "parse: " ++ err
    Chatty.Value _ syntax -> case translateProg syntax of
      Left err -> fail $ "translation: " ++ show err
      Right core -> case tcQasm core of
        Left errs -> fail $ "typecheck: " ++ show errs
        Right prog -> return prog
  -- Force frontend exceptions within the per-file exception/timeout boundary.
  _ <- evaluate $ length $ show typed
  let Prog _ stmts = typed
  (observations, env) <- runStateT (mapM step stmts) Sim.initEnv
  _ <- evaluate $ length $ show env
  let actual = concat observations
  unless (length expected == length actual) $ fail $
    "expected " ++ show (length expected) ++ " assertions, checked " ++ show (length actual)
  mapM_ compareVerdict (zip expected actual)
  return $ length actual
  where
    expectation ["//", "expect-assert", verdict, label]
      | verdict == "true" = return (label, True)
      | verdict == "false" = return (label, False)
    expectation line = fail $ "invalid expectation: " ++ unwords line
    step (SAnnotated _ [Assert assertion] (SBarrier _ [])) = do
      (ok, _) <- Sim.checkAssertion assertion (predicate 1)
      -- Assertions are observations, never assumptions used by later checks.
      return [ok]
    step (SAnnotated _ _ _) = fail "expected a single @assert on an empty barrier"
    step stmt = Sim.simStmt 1 stmt >> return []
    compareVerdict ((label, expected), actual) = unless (expected == actual) $
      fail $ label ++ ": expected " ++ show expected ++ ", got " ++ show actual

main :: IO ()
main = do
  hSetBuffering stdout LineBuffering
  prefixes <- getArgs
  let directory = "tests/assertions/programs"
  files <- sort <$> listDirectory directory
  let selected = [f | f <- files, takeExtension f == ".qasm",
                     null prefixes || any (`isPrefixOf` f) prefixes]
  unless (not $ null selected) $ fail "no matching assertion fixtures"
  results <- forM selected $ \file -> do
    outcome <- try (timeout (10 * 1000000) (runFile $ directory </> file))
      :: IO (Either SomeException (Maybe Int))
    case outcome of
      Left err -> putStrLn ("FAIL " ++ file ++ ": " ++ show err) >> return Nothing
      Right Nothing -> putStrLn ("TIMEOUT " ++ file) >> return Nothing
      Right (Just count) -> do
        putStrLn $ "PASS " ++ file ++ " (" ++ show count ++ " assertions)"
        return $ Just count
  putStrLn $ show (sum [n | Just n <- results]) ++ " assertions checked in " ++
    show (length [() | Just _ <- results]) ++ "/" ++ show (length selected) ++ " fixtures"
  unless (all (/= Nothing) results) exitFailure
