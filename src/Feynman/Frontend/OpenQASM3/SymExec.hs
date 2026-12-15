{-|
Module      : SymExec
Description : Symbolic execution engine
Copyright   : (c) Matthew Amy, 2026
Maintainer  : matt.e.amy@gmail.com
Stability   : experimental
Portability : portable
-}

{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE UndecidableInstances #-}

module Feynman.Frontend.OpenQASM3.SymExec where

import Data.Map (Map)
import qualified Data.Map as Map
import Data.Set (Set)
import qualified Data.Set as Set

import Data.Map.Merge.Strict
  
import Data.Functor.Identity (Identity)

import Data.Complex hiding (conjugate)
import Data.Maybe (fromJust, fromMaybe)
import Data.Bits
import Data.List

import Control.Monad.State.Strict hiding (lift)

import System.CPUTime

import Feynman.Core (ID, discretize, Angle(..))
import Feynman.Algebra.Base
import Feynman.Algebra.Pathsum.Balanced
import Feynman.Algebra.Polynomial.Multilinear
import Feynman.Algebra.SArith2

import Feynman.Frontend.OpenQASM3.Core
import Feynman.Frontend.OpenQASM3.TypeCheck hiding (Env, isConstant, openProcScope, closeProcScope, initEnv)

import qualified Feynman.Util.Unicode as U

import Feynman.Timing

{- Notes

  Data model:
    - Classical store maps Variables to (potentially symbolic) values
    - Quantum heap stores a density operator as pairs of wires:
          |v><w| x |a><b| --> |v>|w>|a>|b>
      Indices for qubit i are 2i and 2i+1
    - Re-writes have to apply on all data and take all data into account

  Execution model:
    - Three types of contexts: global constants, global store, and local store
    - Quantum variables and slices evaluate to lists of indicies
    - Classical variables in r-value context evaluate to their value
    - In lvalue context, evaluate to a view into the store

  Types and values:
    - Angles are currently represented directly as floating values
    
-}

{- Deprecated notes
  1. Eval in Lvalue context to locations, every other context follow to a value
  2. Give instances for Num and Bits on SI, SUI, SB
  3. That would allow us to allocate uint types on the heap as well
  4. Could short cut the refactor by replacing Vpolylist with SInt
-}

{-----------------------------
 Values
 -----------------------------}

-- | Types which have a symbolic component
type SimInteger  = Either Integer (SInt Var) 
type SimUInteger = Either Integer (SUInt Var)
type SimBool     = Either Bool    (SBool Var)

-- | Co-products with a promotion
class SymbolicRepr c t | t -> c where
  symbolicRepr :: c -> t
  concretize :: Either c t -> Maybe c

instance SignBit (SBits a v) v => SymbolicRepr Integer (SBits a v) where
  symbolicRepr = makeSymbolic
  concretize   = either (Just) (fromSymbolic)

instance SymbolicRepr Bool (SBool Var) where
  symbolicRepr = \b -> if b then 1 else 0
  concretize   = either (Just) (fromSymbolicPoly) where
    fromSymbolicPoly b = if isConstant b then Just (1 == b) else Nothing

pattern Concrete c <- Left c where
  Concrete c = Left c

pattern Symbolic c <- Right c where
  Symbolic c = Right c

-- | Promotes a symbolic
promoteRepr :: SymbolicRepr c t => Either c t -> Either c t
promoteRepr = either (Symbolic . symbolicRepr) (Symbolic)

-- | Retrieves the symbolic representation of a value
toSymbolic :: SymbolicRepr c t => Either c t -> t
toSymbolic = either (symbolicRepr) (id)

-- | Unifies the representation of two symbolic types
unifyRepr :: SymbolicRepr c t => Either c t -> Either c t -> Either (c,c) (t,t)
unifyRepr a b  = case (a,b) of
  (Concrete a', Concrete b') -> Concrete (a',b')
  (Concrete a', Symbolic b') -> Symbolic (symbolicRepr a', b')
  (Symbolic a', Concrete b') -> Symbolic (a', symbolicRepr b')
  (Symbolic a', Symbolic b') -> Symbolic (a', b')

-- | Unifies the representation of two symbolic types
unifyRepr2 :: (SymbolicRepr c t, SymbolicRepr d v) => Either c t -> Either d v -> Either (c,d) (t,v)
unifyRepr2 a b  = case (a,b) of
  (Concrete a', Concrete b') -> Concrete (a',b')
  (Concrete a', Symbolic b') -> Symbolic (symbolicRepr a', b')
  (Symbolic a', Concrete b') -> Symbolic (a', symbolicRepr b')
  (Symbolic a', Symbolic b') -> Symbolic (a', b')

-- | Shorthand for applying a unary operator on a symbolic representation
applyUnary :: (c -> c') -> (t -> t') -> Either c t -> Either c' t'
applyUnary a b = either (Left . a) (Right . b)

-- | Shorthand for applying a binary operator on a symbolic representation
applyBinary :: SymbolicRepr c t =>
               (c -> c -> c') ->
               (t -> t -> t') ->
               (Either c t -> Either c t -> Either c' t')
applyBinary a b e = either (Left . uncurry a) (Right . uncurry b) . unifyRepr e

-- | Utility for casting symbolic values
castS :: Maybe a -> a
castS Nothing  = error "Runtime conversion from symbolic to non-symbolic value"
castS (Just a) = a

instance SignBit (SBits a v) v => Num (Either Integer (SBits a v)) where
  (+)         = applyBinary (+) (+)
  (*)         = applyBinary (*) (*)
  (-)         = applyBinary (-) (-)
  negate      = applyUnary negate negate
  abs         = applyUnary abs abs
  signum      = applyUnary signum signum
  fromInteger = Concrete

instance SignBit (SBits a v) v => Bits (Either Integer (SBits a v)) where
  (.&.)        = applyBinary (.&.) (.&.)
  (.|.)        = applyBinary (.|.) (.|.)
  xor          = applyBinary xor xor
  complement   = applyUnary complement complement
  shift a b    = applyUnary (\a -> shift a b) (\a -> shift a b) a
  rotate a b   = applyUnary (\a -> rotate a b) (\a -> rotate a b) a 
  bitSize      = either bitSize bitSize
  bitSizeMaybe = either bitSizeMaybe bitSizeMaybe
  isSigned     = either isSigned isSigned
  testBit      = error "Unimplemented"
  bit          = error "Unimplemented"

-- | Summaries
data Summary =
    GateSummary (Pathsum DMod2)
  | DefSummary  (SBool Var -> [Value] -> Simulator Value)

instance Show Summary where
  show (GateSummary ps) = show ps
  show (DefSummary ps)  = "<closure>"

-- | Values of the simulator
data Value =
    VUnit
  | VUndefined
  | VLoc Int
  | VLocList [Int]
  | VInt SimInteger
  | VUInt SimUInteger  -- Also used to store bit registers and angles
  | VBool SimBool
  | VList [Value]
  | VFloat Double
  | VCmplx (Complex Double)
  | VProc { params :: [(ID, Type)],
            returns :: Maybe Type,
            body :: Stmt ElaboratedType,
            summary :: Maybe Summary }
  | VLinOp (Pathsum DMod2) -- For path sums
  deriving (Show)

-- | Environment bindings
data Binding = Binding { boundType :: Type, boundVal :: Value} deriving (Show)

-- | LValues for assignment
data LValue =
    LID ID
  | LSlice ID [Integer] deriving (Show)

-- | Checks whether a given value is symbolic
symbolicVal :: Value -> Maybe [SBool Var]
symbolicVal v = case v of
  VInt  (Right si)  -> return (unWrap si)
  VUInt (Right sui) -> return (unWrap sui)
  VBool (Right sb)  -> return [sb]
  _                 -> Nothing

-- | Checks whether a given value is symbolic
isConcrete :: Value -> Bool
isConcrete v = case symbolicVal v of
  Nothing -> True
  _       -> False

-- | Checks whether a given value is symbolic
updateSymbolic :: Value -> [SBool Var] -> Value
updateSymbolic v xs = case v of
  VInt  _  -> VInt (Right $ SBits xs)
  VUInt  _ -> VUInt (Right $ SBits xs)
  VBool _  -> VBool (Right $ head xs)
  _        -> v

{-----------------------------
 Simulation environments
 -----------------------------}

-- | Monadic interface for symbolic executions
type SymExecM m = StateT SimEnv m

-- | Basic simulator type
type Simulator = SymExecM IO

-- | Store type
type Store = Map ID Binding

-- | Stack frames
type Frame = [Store]

-- | Execution environment
data SimEnv = SimEnv {
  globals  :: Store,
  inactive :: [Frame],      -- | Inactive stack frames
  active   :: Frame,        -- | Active stack frame
  qheap    :: Pathsum DMod2,
  fresher  :: Map ID Int,   -- | Per-variable freshness
  ghosts   :: [[ID]]        -- | Ghost variables from specifications
} deriving (Show)

-- Testing testing
test_frame1 = [Map.fromList [("a", Binding TBool $ VBool (Right $ ofVar $ PVar 0))]]
test_frame2 = [Map.fromList [("a", Binding TBool $ VBool (Right $ ofVar $ FVar "a"))]]
test_frame3 = [Map.fromList [("c", Binding (TFloat Nothing) $ VFloat 2.0),
                             ("a", Binding TBool $ VBool (Right $ ofVar $ FVar "a"))]]
test_frame4 = [Map.fromList [("d", Binding (TInt $ Just 2) $ VInt $ Right (SBits [ofVar (FVar "x"), ofVar (FVar "y") + ofVar (PVar 1)]))]]

test_env1 = SimEnv Map.empty [] test_frame1 (fresh .> hgate .> hgate) Map.empty
test_env2 = SimEnv Map.empty [test_frame2] [Map.empty] (fresh .> hgate .> hgate) Map.empty
test_env3 = SimEnv Map.empty [] test_frame3 (fresh .> hgate .> hgate) Map.empty
test_env4 = SimEnv Map.empty [test_frame3] test_frame4 (fresh .> hgate .> hgate) Map.empty
test_env5 = SimEnv Map.empty [test_frame1, test_frame2] test_frame3 (fresh .> hgate .> hgate) Map.empty

-- | Pretty print a store
ppStore :: String -> Store -> [String]
ppStore pref = map ppBinding . Map.toList where
  ppBinding (a,b) = pref ++ show a ++ "\t\t --> " ++ show b

-- | Pretty print a stack frame
ppFrame :: String -> Frame -> [String]
ppFrame pref = intercalate ["---"] . map (ppStore pref)

-- | Pretty print an environment
ppEnv :: SimEnv -> [String]
ppEnv env = ["Globals:"] ++ ppStore "\t" (globals env) ++
            ["Active frame:"] ++ ppFrame "\t" (active env) ++
            concatMap (\(frame, i) -> ["Inactive #" ++ show i ++ ":"] ++ ppFrame "\t" frame) (zip (inactive env) [1..]) ++
            ["Heap:"] ++ ["\t" ++ show (qheap env)]

-- | Shortcut for printing
printEnv :: SimEnv -> IO ()
printEnv = mapM_ putStrLn . ppEnv

-- | Pretty print an environment without globals
ppEnv' :: SimEnv -> [String]
ppEnv' env = ["Active frame:"] ++ ppFrame "\t" (active env) ++
            concatMap (\(frame, i) -> ["Inactive #" ++ show i ++ ":"] ++ ppFrame "\t" frame) (zip (inactive env) [1..]) ++
            ["Heap:"] ++ ["\t" ++ show (qheap env)]

-- | Shortcut for printing
printEnv' :: SimEnv -> IO ()
printEnv' = mapM_ putStrLn . ppEnv'

-- | Squashes all symbolic values onto a single pathsum for re-writing
compress :: SimEnv -> (Pathsum DMod2, Int, [[Map ID (Int, Int)]])
compress env = foldr go (qheap env, outDeg (qheap env), []) frames where
  frames = active env : inactive env

  go frame (ps, trim, framerefs) =
    let (ps', frameref) = foldr goScope (ps, []) frame in
      (ps', trim, frameref:framerefs)

  goScope scope (ps, scoperefs) =
    let (ps', scoperef) = foldr absorb (ps, Map.empty) (Map.toList scope) in
      (ps', scoperef:scoperefs)

  absorb (id, val) (ps, ref) = case symbolicVal (boundVal val) of
    Nothing -> (ps, ref)
    Just xs ->
      let ps' = ps { outDeg = outDeg ps + (length xs),
                     outVals = outVals ps ++ xs }
      in
        (ps', Map.insert id (outDeg ps, length xs) ref)

-- | Reverses compress
decompress :: SimEnv -> (Pathsum DMod2, Int, [[Map ID (Int, Int)]]) -> SimEnv
decompress env (ps, trim, refs) = env { inactive = inactive',
                                        active   = active',
                                        qheap    = ps' }
  where ps'       = ps { outDeg = trim,
                         outVals = take trim $ outVals ps }
        active'   = updateFr (active env, head refs)
        inactive' = map updateFr $ zip (inactive env) (tail refs)

        updateFr  = map (uncurry update) . (uncurry zip)
        update    = merge preserveMissing dropMissing (zipWithMatched rule)

        rule _ o (s,l) = o { boundVal = updateSymbolic (boundVal o) (take l $ drop s $ outVals ps) }

-- | Simplifies a symbolic environment
simplifyEnv :: Simulator ()
simplifyEnv = do
  env <- get
  let (ps, trim, ref) = compress env
  put $ decompress env (grind ps, trim, ref)

{-----------------------------
 Data utilities
 -----------------------------}

-- | Indexes a value
indexVal :: Value -> Value -> Value
indexVal val idx = case (val, resolve idx) of
    (VLocList xs, Concrete j)  -> VLoc $ xs!!(fromInteger j)
    (VLocList xs, Symbolic js) -> VLocList $ [xs!!(fromInteger j) | j <- js]
    (VInt si, Concrete j)      -> case si of
      Concrete i -> VBool . Concrete $ testBit i (fromInteger j)
      Symbolic i -> VBool . Symbolic $ testBitS i (fromInteger j)
    (VInt si, Symbolic js)     -> case si of
      Concrete i -> VUInt . Concrete $ fromBits [if testBit i (fromInteger j) then 1 else 0 | j <- js]
      Symbolic i -> VUInt . Symbolic . SBits $ [testBitS i (fromInteger j) | j <- js]
    (VUInt si, Concrete j)     -> case si of
      Concrete i -> VBool . Concrete $ testBit i (fromInteger j)
      Symbolic i -> VBool . Symbolic $ testBitS i (fromInteger j)
    (VUInt si, Symbolic js)    -> case si of
      Concrete i -> VUInt . Concrete $ fromBits [if testBit i (fromInteger j) then 1 else 0 | j <- js]
      Symbolic i -> VUInt . Symbolic . SBits $ [testBitS i (fromInteger j) | j <- js]
    _                       -> error "non indexable expression"
  where resolve idx = case idx of
          VList ids -> Symbolic $ map resolveInt ids
          _         -> Concrete $ resolveInt idx
        fromBits    = foldr (+) 0 . map foo . zip [0..]
        foo (i,b)   = b `shiftL` i

-- | Resolves a value to a (non-symbolic) integer
resolveInt :: Value -> Integer
resolveInt val = case val of
  VInt si  -> fromIntegral $ castS $ concretize si
  VUInt si -> fromIntegral $ castS $ concretize si
  VBool sb -> if (castS $ concretize sb) then 1 else 0
  _        -> error "Unexpected non-integral expression"

-- | Gets the root of an lvalue
getRoot :: LValue -> ID
getRoot (LID id)      = id
getRoot (LSlice id _) = id

-- | Resolves an l-value to a list of location
resolveLoc :: LValue -> Simulator [Int]
resolveLoc lval = do
  binding <- searchBinding (getRoot lval)
  case (binding, lval) of
    (VLoc i, LID _)            -> return [i]
    (VLocList xs, LID _)       -> return xs
    (VLocList xs, LSlice _ ys) -> return $ [xs!!(fromInteger i) | i <- ys]
    _                          ->
      error $ "Could not resolve access path to a qubit identifier"

-- | Promotes a bit to an int
intOfBit :: Bool -> Integer
intOfBit b = if b then 1 else 0

{-----------------------------
 Environmental utilities
 -----------------------------}

-- | Initial environment
initEnv :: SimEnv
initEnv = SimEnv Map.empty [] [Map.empty] (ket []) Map.empty [[]]

-- | Initial environment
globalCtx :: SimEnv -> SimEnv
globalCtx env = initEnv { globals = globals env, ghosts = ghosts env }

-- | Opens a new local scope
openScope :: Simulator ()
openScope = modify $ \env -> env { active = Map.empty : active env,
                                   ghosts = [] : ghosts env }

-- | Closes the current local scope
closeScope :: Simulator ()
closeScope = modify $ \env -> env { active = tail $ active env,
                                    ghosts = tail $ ghosts env }

-- | Opens a new procedure scope
openProcScope :: Simulator ()
openProcScope = modify $ \env -> env { active   = [Map.empty],
                                       inactive = active env : inactive env,
                                       ghosts   = [] : ghosts env }

-- | Restores the local scope after a procedure
closeProcScope :: Simulator ()
closeProcScope = modify $ \env -> env { active   = head (inactive env),
                                        inactive = tail (inactive env),
                                        ghosts   = tail $ ghosts env }

-- | Finds a binding in the environment
lookupBinding :: ID -> Simulator Binding
lookupBinding id = do
  res <- gets $ \env -> msum . map (Map.lookup id) $ (active env ++ [globals env])
  case res of
    Nothing -> error $ "Fatal: no binding found for " ++ show id
    Just v  -> return v

-- | Looks up the value of a binding for expression evaluation.
searchBinding :: ID -> Simulator Value
searchBinding id = boundVal <$> lookupBinding id

-- | Determines whether the current scope is global
isTopLevel :: SimEnv -> Bool
isTopLevel env = null (inactive env) && (length (active env) == 1)

-- | Adds a binding to the environment
declare :: Bool -> ID -> Type -> Value -> Simulator ()
declare isGlobal id typ val = do
  env <- get
  let (b:bs) = active env
  case isGlobal && isTopLevel env of
    True  -> put $ env { globals = Map.insert id (Binding typ val) (globals env) }
    False -> put $ env { active = (Map.insert id (Binding typ val) b) : bs }

-- | Binds parameters of a function
declareParams :: [(ID, Type)] -> [Value] -> Simulator ()
declareParams params args = mapM_ go $ zip params args where
  go ((id,typ), val) = declare False id typ val

-- | Returns a fresh symbolic identifier for a variable
freshen :: ID -> Simulator String
freshen vid = do
  vnum <- gets (Map.findWithDefault 0 vid . fresher)
  modify $ \env -> env { fresher = Map.insert vid (vnum+1) (fresher env) }
  case vnum of
    0 -> return vid
    _ -> return $ vid ++ "_" ++ show vnum

-- | Gives the unicode representation of the ith offset of v
index :: ID -> Integer -> String
index v i = U.sub v i

-- | Initilizes a new variable
initializeVar :: ID -> Type -> Simulator Value
initializeVar id typ = case typ of
  TBit          -> do
    id' <- freshen id
    return . VBool . Symbolic $ ofVar (FVar id')
  TBool         -> do
    id' <- freshen id
    return . VBool . Symbolic $ ofVar (FVar id')
  TCReg l       -> do
    id' <- freshen id
    return . VUInt . Symbolic $ SBits [genPoly id' i | i <- [0..l-1]]
  TUInt (Just l) -> do
    id' <- freshen id
    return . VUInt . Symbolic $ SBits [genPoly id' i | i <- [0..l-1]]
  TInt (Just l) -> do
    id' <- freshen id
    return . VInt . Symbolic $ SBits [genPoly id' i | i <- [0..l-1]]
  TQBit         -> do
    id' <- freshen id
    ~(VLocList [x]) <- allocHeap id' 1
    return $ VLoc x
  TQReg l       -> do
    id' <- freshen id
    allocHeap id' l
  _ -> return VUndefined
  TUInt Nothing -> return VUndefined
  TInt Nothing  -> return VUndefined
  TAngle _      -> return VUndefined
  TFloat _      -> return VUndefined
  TCmplx _      -> return VUndefined
  where genPoly id i = ofVar (FVar $ index id i)

-- | Replaces a value in the active frame
updateEnv :: ID -> Value -> Simulator ()
updateEnv id val = modify $ \env -> env { active = go (active env) } where
  go []     = []
  go (x:xs) = case Map.lookup id x of
    Just b  -> Map.insert id (b { boundVal = val }) x : xs
    Nothing -> x : go xs

-- | Adds a summary to a procedure binding
addSummary :: ID -> Summary -> Simulator ()
addSummary id s = modify $ \env -> env { globals = go (globals env) } where
  go = Map.adjust (\b -> b { boundVal = (boundVal b) { summary = Just s } }) id

-- | Assigns a value to an access path
assignL :: SBool Var -> Value -> LValue -> Value -> Simulator ()
assignL p old lval val
  | p == 0                                     = return ()
  | p == 1, LID id <- lval                     = updateEnv id val
  | p == 1 && isConcrete old && isConcrete val = case lval of
      LSlice id lst ->
        let oldInt  = case old of
              VUInt (Concrete i) -> i
              VInt  (Concrete i) -> i
            chnInt = case val of
              VUInt (Concrete j) -> j
              VBool (Concrete b) -> if b then 1 else 0
            newInt = setBits oldInt lst chnInt
            val'   = case old of
              VUInt _ -> VUInt $ Concrete $ newInt
              VInt _  -> VInt $ Concrete $ newInt
        in
          updateEnv id val'
  | otherwise =
    let n       = getLength old
        m       = getLength val
        (id,sl,k) = case lval of
          LID id        -> (id, take (max n m) [0..], max n m)
          LSlice id lst -> (id, lst, max n (fromInteger $ 1 + (maximum lst)))
        oldBits = symbolicBits k old
        chnBits = symbolicBits (length sl) val
        newBits = updateBits oldBits sl chnBits
        val'    = case old of
          VUInt _ -> VUInt $ Symbolic $ SBits newBits
          VInt _  -> VInt $ Symbolic $ SBits newBits
          VBool _ -> VBool $ Symbolic $ head newBits
    in
      updateEnv id val'
  where setBits i lst j =
          let go i (iidx, jidx) =
                if testBit j jidx then setBit i iidx else clearBit i iidx
          in
            foldl' go i $ zip (map fromInteger lst) [0..]
        getLength val = case val of
          VUInt v -> length $ unWrap $ toSymbolic v
          VInt v  -> length $ unWrap $ toSymbolic v
          VBool v -> 1
        symbolicBits n val = case val of
          VUInt v -> unWrap $ setWidth (toSymbolic v) n
          VInt v  -> unWrap $ setWidth (toSymbolic v) n
          VBool v -> [toSymbolic v]
        updateBits i lst j =
          let go i (iidx, jidx) =
                let (xs,xs') = splitAt iidx i
                    (a,b)    = (head xs',j!!jidx)
                in
                  xs ++ [p*b + (1 + p)*a] ++ tail xs'
          in
            foldl' go i $ zip (map fromInteger lst) [0..] where

-- | Finds all variables in a list of values
expandVars :: [Value] -> [ID]
expandVars = map unF . Set.toList . foldr (\a -> Set.union (go a)) Set.empty
  where go x = case symbolicVal x of
          Just ls -> Set.unions $ map vars ls
          Nothing -> Set.empty
            
{-----------------------------
 Path sum utilities
 -----------------------------}

-- | Retrieves the number of qubits on the heap
heapWidth :: Simulator Int
heapWidth = gets ((`div` 2) . outDeg . qheap)

-- | Index of the prime qubit
prime :: (Integral a, Integral b) => a -> b
prime i = fromIntegral $ i*2

-- | Index of the dual qubit
dual :: (Integral a, Integral b) => a -> b
dual i = fromIntegral $ i*2 + 1

-- | Allocates space on the heap
allocHeap :: String -> Integer -> Simulator Value
allocHeap pref size =
  let initSt = \i -> [ofVar (index pref i), ofVar (index (pref ++ "'") i)]
      initPS = ket $ concatMap initSt [0..size-1]
  in do
    loc <- heapWidth
    modify $ \env -> env { qheap = (qheap env) <> initPS }
    return $ VLocList [loc..loc+(fromInteger size)-1]

-- | Standard library
stdlib :: Map ID ([Value] -> Pathsum DMod2)
stdlib = Map.fromList $
  [("x", \_ -> xgate),
   ("y", \_ -> ygate),
   ("z", \_ -> zgate),
   ("h", \_ -> hgate),
   ("cx", \_ -> cxgate),
   ("cy", \_ -> (identity 1 <> sdggate .> cxgate .> identity 1 <> sgate)),
   ("cz", \_ -> czgate),
   ("ch", \_ -> chgate),
   ("id", \_ -> identity 1),
   ("s", \_ -> sgate),
   ("sdg", \_ -> sdggate),
   ("t", \_ -> tgate),
   ("tdg", \_ -> tdggate),
   ("ccx", \_ -> ccxgate),
   ("swap", \_ -> swapgate),
   ("gphase", \[o] -> gPhase (evalHalfAngle o) <> gPhase (evalHalfAngle o)),
   ("p", \[o] -> rzgate (evalAngle o)),
   ("rz", \[o] -> qasmrz (evalHalfAngle o)),
   ("rx", \[o] -> hgate .> qasmrz (evalHalfAngle o) .> hgate),
   ("ry", \[o] -> sdggate .> hgate .> qasmrz (evalHalfAngle o) .> hgate .> sgate),
   ("cp", \[o] -> controlled $ rzgate (evalAngle o)),
   ("crz", \[o] -> controlled $ qasmrz (evalHalfAngle o)),
   ("u3", \_ -> error "u3 gate not supported"),
   ("u2", \_ -> error "u2 gate not supported"),
   ("u1", \_ -> error "u1 gate not supported"),
   ("cu1", \_ -> error "cu1 gate not supported"),
   ("cu3", \_ -> error "cu3 gate not supported")]
  where evalHalfAngle o  = case o of
          VFloat d -> fromDyadic . discretize . Continuous $ d/2.0
          _ -> error "Invalid angle"
        evalAngle o  = case o of
          VFloat d -> fromDyadic . discretize . Continuous $ d
          _ -> error "Invalid angle"
        qasmrz theta = (rzgate theta .> rzgate theta) <> gPhase (-theta)


-- | Transforms a pure-state operator to a dual-rail one
toDualRail :: Pathsum DMod2 -> Pathsum DMod2
toDualRail ps
  | inDeg ps /= outDeg ps = error "Can't channelize non-square operator"
  | otherwise = primePS .> dualPS where
      n = outDeg ps
      primePS = embed ps n (\i -> 2*i) (\i -> 2*i)
      dualPS  = embed (conjugate ps) n (\i -> 2*i+1) (\i -> 2*i+1)

-- | Resets a qubit
resetQ :: Integral a => SBool Var -> a -> Simulator ()
resetQ p i = modify $ \env -> env { qheap = reset (qheap env) } where
  reset = applyPControlled resetGate p [prime i, dual i]

-- | Measures a qubit and return the (symbolic) result
measureQ :: Integral a => SBool Var -> a -> Simulator (SBool Var)
measureQ p i = do
  modify $ \env -> env { qheap = measure (qheap env) }
  gets $ \env -> (outVals $ qheap env)!!(prime i)
  where measure = applyPControlled measureGate p [prime i, dual i]

-- | Applies an operator to a list of prime qubits
applyBlock :: Integral a => SBool Var -> [a] -> Pathsum DMod2 -> Simulator ()
applyBlock p is ps = modify $ \env -> env { qheap = f (qheap env) } where
  f = applyPControlled ps p (concatMap (\i -> [prime i, dual i]) is)

-- | Applies a summary
applySummary :: SBool Var ->
                [(ID, Type)] ->
                [Value] ->
                Maybe Type ->
                Pathsum DMod2 ->
                Simulator Value
applySummary p params args ret summ = do
  let (qargs, cargs) = partition (isQuantum . snd . fst) $ zip params args
  let (summInst, ret) = peelReturn $ foldr applyArg summ cargs
  let indices  = foldr collectIdx [] qargs
  applyBlock p indices summInst
  return ret

  where applyArg ((id, ty), VBool b) = substFree id (toSymbolic b)
        applyArg ((id, ty), val)     =
          let bits = zip [0..] $ getBits (fromInteger $ getWidth ty) val in
            flip (foldr (\(i,b) -> substFree (index id i) b)) bits

        getBits n val = case val of
          VUInt ui -> unWrap $ setWidth (toSymbolic ui) n
          VInt i   -> unWrap $ setWidth (toSymbolic i) n
          _        -> error "Unexpected"

        getWidth ty = case ty of
          TBool           -> 1
          TBit            -> 1
          TCReg j         -> j
          TUInt (Just j)  -> j
          TInt (Just j)   -> j
          TAngle (Just j) -> j
          _               -> error "Unexpected"

        collectIdx ((id, ty), val) = case val of
          VLoc i      -> (i:)
          VLocList is -> (is ++)
          _           -> error "Unexpected"

        formatBits ty val = case (ty, val) of
          (TBool,   [b]) -> VBool $ Symbolic b
          (TBit,    [b]) -> VBool $ Symbolic b
          (TCReg _, xs)  -> VUInt $ Symbolic $ SBits xs
          (TUInt _, xs)  -> VUInt $ Symbolic $ SBits xs
          (TAngle _, xs) -> VUInt $ Symbolic $ SBits xs
          (TInt _, xs)   -> VInt $ Symbolic $ SBits xs
          _              -> error "Unexpected"

        peelReturn ps = case ret of
          Nothing -> (ps, VUnit)
          Just ty ->
            let len   = fromInteger $ getWidth ty
                (h,r) = splitAt (length l - len) l where l = outVals ps
                ps'   = ps { outDeg = outDeg ps - len, outVals = h }
            in
              (ps', formatBits ty r)
            

-- | Generates a path sum for a basic gate
generateGateSummary :: ID -> [Value] -> Simulator (Pathsum DMod2)
generateGateSummary id cargs = case Map.lookup id stdlib of
  Just ps -> return $ ps cargs
  Nothing -> do
    binding <- searchBinding id
    case binding of
      VProc _ _ _ (Just (GateSummary ps)) -> return ps
      VProc params ret body Nothing       -> do
        let (cparams, qparams) = span ((/= TQBit) . snd) params
        compileGate cparams cargs qparams body

-- | Compiles a gate to a path sum
compileGate :: [(ID, Type)] ->
               [Value] ->
               [(ID, Type)] ->
               Stmt ElaboratedType ->
               Simulator (Pathsum DMod2)
compileGate cparams cargs qparams body = do
  openProcScope

  let n = length qparams

  declareParams cparams cargs
  declareParams qparams (map VLoc [0..n-1])

  ps <- go (identity n) body

  closeProcScope
  return $ grind ps

  where go ps stmt = case stmt of
          SSkip _             -> return ps
          SBarrier _ _        -> return ps
          SPragma _ _         -> return ps
          SAnnotated _ _ stmt -> go ps stmt

          SBlock _ stmts      -> do
            openScope
            ret <- foldM go ps stmts
            closeScope
            return ret

          SFor _ (id, typ) expr stmt -> do
            v <- evalExpr 1 expr
            ty <- evalType typ
            case v of
              VList list -> do
                let iter ps val = declare False id ty val >> go ps stmt
                openScope
                ret <- foldM iter ps list
                closeScope
                return ret
              _          -> error "Fatal: couldn't reduce for loop to a list"

          SGateCall _ mods gid cs qs -> do
            cs'  <- mapM (evalExpr 1) cs
            qs'  <- concat <$> mapM (evalAP 1 >=> resolveLoc) qs
            mod' <- evalModifiers mods
            gate <- generateGateSummary gid cs'
            return $ applyOn (mod' gate) qs' ps

          _ -> error $ "Unexpected statement in gate body: " ++ show stmt

-- | Compiles a procedure to a path sum
compileDef :: [(ID, Type)] -> Stmt ElaboratedType -> Maybe Type -> Simulator Summary
compileDef params body returns = do
  -- Generate a base path sum summary of the body
  summ <- summarizeBody

  -- Return a function applying the summary to the state
  return  . DefSummary $ applySummary summ

  where summarizeBody = do
          outer <- get
          put $ globalCtx outer

          -- Initialize the state
          let (qargs, cargs) = partition (isQuantum . snd) $ params
          mapM_ initializeQuantum qargs
          mapM_ initializeClassical cargs

          -- Run the body
          ret <- simStmt 1 body

          -- Tensor on the output
          ps <- gets qheap
          let ps' = insertReturn ps ret

          -- Restore the context & return
          put outer
          return $ grind ps'

        applySummary summ p vals = do
          let (qs, cs) = partition (isQuantum . snd . fst) $ zip params vals
          origPS <- gets qheap
          let d = outDeg origPS

          -- Tensor on the classical arguments
          let csret = case returns of
                Nothing -> cs
                Just ty -> cs ++ [(("ret", ty), VInt $ Concrete 0)]
          let ps = flip (foldl insertArg) csret origPS

          -- Calculate indicies
          let qloc = foldr collectIdx [] qs
          let qidx = concatMap (\i -> [prime i, dual i]) qloc
          let cidx = [d..outDeg ps - 1]

          -- Apply the summary
          let ps' = applyPControlled summ p (qidx ++ cidx) ps

          -- Grab the return
          let (ps'', ret) = peelReturn d ps'

          -- Apply the update and return
          modify $ \env -> env { qheap = ps'' }

          --simplifyEnv
          return ret

        initializeQuantum (id, ty) = case ty of
          TQBit -> do
            n <- heapWidth
            modify $ \env -> env { qheap = qheap env <> identity 2 }
            declare False id ty $ VLoc n
          TQReg m -> do
            n <- heapWidth
            let m' = fromIntegral m
            modify $ \env -> env { qheap = qheap env <> identity (2*m') }
            declare False id ty $ VLocList [n..n+m'-1]
            
        initializeClassical (id, ty) = do
          n <- gets $ outDeg . qheap
          let width = getWidth ty
          modify $ \env -> env { qheap = qheap env <> identity width }
          let bits = [ofVar (IVar i) | i <- [n..n+width - 1]]
          declare False id ty $ formatBits ty bits

        insertArg ps ((id, ty), val) =
          let bits = getBits (fromInteger $ getWidth ty) val in
            ps { outDeg = outDeg ps + length bits,
                 outVals = outVals ps ++ bits }

        insertReturn ps ret = case (ret, returns) of
          (Nothing, Nothing) -> ps
          (Just r, Just ty)  ->
            let bits = getBits (fromInteger $ getWidth ty) r in
              ps { inDeg = inDeg ps + length bits,
                   outDeg = outDeg ps + length bits,
                   outVals = outVals ps ++ bits }

        peelReturn d ps =
          let trim = ps { outDeg = d, outVals = take d (outVals ps) }
              ret  = case returns of
                Nothing -> VUnit
                Just ty ->
                  let bits = reverse . take (getWidth ty) . reverse $ outVals ps in
                    formatBits ty bits
          in
            (trim, ret)

        getBits n val = case val of
          VBool b  -> [toSymbolic b]
          VUInt ui -> unWrap $ setWidth (toSymbolic ui) n
          VInt i   -> unWrap $ setWidth (toSymbolic i) n
          _        -> error "Unexpected"

        getWidth ty = fromInteger $ case ty of
          TBool           -> 1
          TBit            -> 1
          TCReg j         -> j
          TUInt (Just j)  -> j
          TInt (Just j)   -> j
          TAngle (Just j) -> j
          _               -> error "Unexpected"

        collectIdx ((id, ty), val) = case val of
          VLoc i      -> (i:)
          VLocList is -> (is ++)
          _           -> error "Unexpected"

        formatBits ty val = case (ty, val) of
          (TBool,   [b]) -> VBool $ Symbolic b
          (TBit,    [b]) -> VBool $ Symbolic b
          (TCReg _, xs)  -> VUInt $ Symbolic $ SBits xs
          (TUInt _, xs)  -> VUInt $ Symbolic $ SBits xs
          (TAngle _, xs) -> VUInt $ Symbolic $ SBits xs
          (TInt _, xs)   -> VInt $ Symbolic $ SBits xs
          _              -> error "Unexpected"

{-----------------------------
 Casting & data operations
 -----------------------------}
  
-- | Casts a value of one type as another type
castValue :: Type -> Value -> Simulator Value
castValue ty val = case ty of
  TBit -> castValue TBool val
  TRange t -> case val of
    VList xs -> VList <$> mapM (castValue t) xs;
    _ -> error "Range conversion requires a list"
  TBool -> case val of
    VBool _  -> return val
    VInt  i  -> return . VBool $ applyUnary (/= 0) (sNEq 0) i
    VUInt  i -> return . VBool $ applyUnary (/= 0) (sNEq 0) i
    VFloat f -> return . VBool . Concrete $ f /= 0.0
      
  TInt m -> case val of
    VBool b     -> return . VInt $ applyUnary (intOfBit) (setWidthM m . SBits . (:[0])) b
    VInt i      -> return . VInt $ applyUnary (normalizeI m) (setWidthM m) i
    VUInt i     -> return . VInt $ applyUnary (normalizeI m) (setWidthM m . promoteUnsigned) i
    VFloat f    -> return . VInt . Concrete . normalizeI m . truncate $ f

  TUInt m -> case val of
    VBool b     -> return . VUInt $ applyUnary (intOfBit) (setWidthM m . SBits . (:[])) b
    VInt i      -> return . VUInt $ applyUnary (normalizeUI m) (setWidthM m . convertSign) i
    VUInt i     -> return . VUInt $ applyUnary (normalizeUI m) (setWidthM m) i
    VFloat f    -> return . VUInt . Concrete . normalizeUI m . truncate $ f

  TFloat _ -> case val of
    VInt si  -> return . VFloat . fromIntegral . castS . concretize $ si
    VUInt si -> return . VFloat . fromIntegral . castS . concretize $ si
    VFloat f -> return val
    VBool sb -> return . VFloat . fromIntegral . intOfBit . castS . concretize $ sb

  TAngle _ -> case val of
    VFloat f  -> return . VFloat $ f

  TCReg m -> case val of
    VInt i -> return . VUInt $ applyUnary (normalizeUI (Just m)) (setWidthM (Just m) . convertSign) i
    VUInt i -> return . VUInt $ applyUnary (normalizeUI (Just m)) (setWidthM (Just m)) i
    VBool b -> return . VUInt $ applyUnary intOfBit (setWidthM (Just m) . SBits . (:[])) b

  _ -> error "Runtime cast error"
  
  where normalizeUI Nothing  ci = ci
        normalizeUI (Just m) ci = ci .&. ((1 `shiftL` (fromIntegral m)) - 1)
        normalizeI Nothing  ci = ci
        normalizeI (Just m) ci =
          let bits = ci .&. ((1 `shiftL` (fromIntegral m)) - 1)
              modu = 1 `shiftL` (fromIntegral $ m - 1)
          in
            if bits >= modu then bits - (modu `shiftL` 1) else bits
        setWidthM Nothing  si = si
        setWidthM (Just m) si = setWidth si (fromIntegral m)
{-----------------------------
 Simulation
 -----------------------------}

-- | Evaluates a type expression
evalType :: TypeExpr ElaboratedType -> Simulator Type
evalType typ = case typ of
  TQBit -> return TQBit
  TBit -> return TBit
  TBool -> return TBool
  TUnit -> return TUnit

  TCReg e -> liftM TCReg $ evalToInt e
  TQReg e -> liftM TQReg $ evalToInt e

  TUInt me  -> liftM TUInt  $ maybe (return Nothing) (liftM Just . evalToInt) me
  TInt me   -> liftM TInt   $ maybe (return Nothing) (liftM Just . evalToInt) me
  TAngle me -> liftM TAngle $ maybe (return Nothing) (liftM Just . evalToInt) me
  TFloat me -> liftM TFloat $ maybe (return Nothing) (liftM Just . evalToInt) me
  TCmplx me -> liftM TCmplx $ maybe (return Nothing) (liftM Just . evalToInt) me

  TRange ts -> liftM TRange $ evalType ts

  TGate c q -> return $ TGate c q
  TProc args ret -> do
    args' <- mapM evalType args
    ret'  <- maybe (return Nothing) (liftM Just . evalType) ret
    return $ TProc args' ret'

  where evalToInt = liftM (toInteger . resolveInt) . evalExpr 1

-- | Evaluates a list of modifiers
evalModifiers :: [Modifier ElaboratedType] -> Simulator (Pathsum DMod2 -> Pathsum DMod2)
evalModifiers = liftM (foldr (.) (\x -> x)) . mapM go where

  go :: Modifier ElaboratedType -> Simulator (Pathsum DMod2 -> Pathsum DMod2)
  go mod = case mod of
    MInv _               -> return dagger
    MCtrl _ neg Nothing  -> return (if neg then negControlled else controlled)
    MCtrl _ neg (Just n) -> do
      let ctrl = if neg then negControlled else controlled
      i <- liftM resolveInt $ evalExpr 1 n
      return $ \ps -> (iterate ctrl ps)!!(fromInteger i)
    MPow _ n -> do
      i <- liftM resolveInt $ evalExpr 1 n
      return $ \ps -> (iterate ((.>) ps) ps)!!(fromInteger $ i-1)

-- | Evaluates an access path
evalAP :: SBool Var -> AccessPath ElaboratedType -> Simulator LValue
evalAP p (AVar _ vid)          = return $ LID vid
evalAP p ap@(AIndex _ vid idx) = evalExpr p idx >>= return . LSlice vid . go
  where go idx = case idx of
          VInt  (Concrete i) -> [i]
          VUInt (Concrete i) -> [i]
          VList xs -> concatMap go xs
          _ -> error $ "Symbolic or non-integral index in expression " ++ prettyPrintAP ap

-- | Evaluates an expression
evalExpr :: SBool Var -> Expr ElaboratedType -> Simulator Value
evalExpr p expr = case expr of
  EInt _ n     -> return $ VInt $ Concrete n
  EFloat _ f   -> return $ VFloat f 
  ECmplx _ c   -> return $ VCmplx c
  EBool _ b    -> return $ VBool $ Concrete b 
  EPi _        -> return $ VFloat pi
  EIm _        -> return $ VCmplx (0 :+ 1)
  EBits _ bs   -> return $ VUInt $ Symbolic $ SBits (map (\b -> if b then 1 else 0) (reverse bs))

  ECast _ t e  -> do
    t' <- evalType t
    v <- evalExpr p e >>= castValue t'
    return $ v

  EMeasure _ e -> do
    v <- evalExpr p e
    case v of
      VLoc l      -> liftM (VBool . Symbolic) $ measureQ p l
      VLocList ls -> liftM (VUInt . Symbolic . SBits) $ mapM (measureQ p) ls

  EVar _ id   -> searchBinding id

  EIndex _ x i -> do
    x' <- evalExpr p x
    i' <- evalExpr p i
    return $ indexVal x' i'

  ESet _ l    -> do
    set <- mapM (evalExpr p) l
    return $ VList set

  ESlice _ start step stop -> do
    start' <- liftM resolveInt $ evalExpr p start
    stop'  <- liftM resolveInt $ evalExpr p stop
    step'  <- maybe (return Nothing) (liftM (Just . resolveInt) . evalExpr p) step
    case step' of
      Just s  -> return $ VList [ VInt (Concrete $ toInteger i) | i <- [start', start'+s .. stop']]
      Nothing -> return $ VList [ VInt (Concrete $ toInteger i) | i <- [start'..stop'] ]

  EUOp annotation uop a -> do
    v <- evalExpr p a
    evalUop uop v >>= castValue (ty annotation)

  -- Special case for modular exponentiation
  EBOp t (EBOp _ a PowOp b) ModOp c -> do
    v1 <- evalExpr p a
    v2 <- evalExpr p b
    v3 <- evalExpr p c
    result <- evalModExp v1 v2 v3
    if isQuantum (ty t) then return result else castValue (ty t) result

  EBOp t a bop b -> do
    v1 <- evalExpr p a
    v2 <- evalExpr p b
    result <- evalBop v1 bop v2
    if isQuantum (ty t) then return result else castValue (ty t) result

  ECall _ id args -> do
    binding <- searchBinding id
    args'   <- mapM (evalExpr p) args
    case binding of
      VProc params returns  _ (Just (DefSummary closure)) -> do
        closure p args'
      VProc params _ body Nothing                         -> do
        openProcScope
        declareParams params args'
        ret <- simStmt p body
        closeProcScope
        case ret of
          Nothing -> return VUnit
          Just v  -> return v

  _ -> error $ show expr


-- | Evaluates a unary operator on a value
evalUop :: UOp -> Value -> Simulator Value
evalUop op val = case (op, val) of
  (LogicalNotOp, _) -> evalUop NegOp val
  (SinOp, VFloat f) -> return . VFloat $ sin f
  (CosOp, VFloat f) -> return . VFloat $ cos f
  (TanOp, VFloat f) -> return . VFloat $ tan f
  (ArccosOp, VFloat f) -> return . VFloat $ acos f
  (ArcsinOp, VFloat f) -> return . VFloat $ asin f
  (ArctanOp, VFloat f) -> return . VFloat $ atan f
  (CeilOp, VFloat f) -> return . VFloat . fromIntegral $ ceiling f
  (FloorOp, VFloat f) -> return . VFloat . fromIntegral $ floor f
  (ExpOp, VFloat f) -> return . VFloat $ exp f
  (ExpOp, VCmplx f) -> return . VCmplx $ exp f
  (LnOp, VFloat f) -> return . VFloat $ log f
  (SqrtOp, VFloat f) -> return . VFloat $ sqrt f
  (SqrtOp, VCmplx f) -> return . VCmplx $ sqrt f
  (RealOp, VCmplx f) -> return . VFloat $ realPart f
  (ImOp, VCmplx f) -> return . VFloat $ imagPart f
  (NegOp, VBool b) -> return . VBool $ applyUnary (not) (1+) b
  (NegOp, VInt i) -> return . VInt $ complement i
  (NegOp, VUInt i) -> return . VUInt $ complement i
  (UMinusOp, VInt i) -> return . VInt $ negate i
  (UMinusOp, VUInt i) -> return . VUInt $ negate i
  (UMinusOp, VFloat f) -> return . VFloat $ (-f)
  (UMinusOp, VCmplx f) -> return . VCmplx $ (-f)
  (PopcountOp, VUInt i) -> return . VUInt $ applyUnary (fromIntegral . popCount) (sPopcount) i
  _ -> error "Runtime error: invalid unary operation"

-- | Evaluates a binary operator on values
evalBop :: Value -> BinOp -> Value -> Simulator Value
evalBop v1 op v2 = case (op, v1, v2) of
  (LogicalAndOp, _, _)          -> evalBop v1 AndOp v2
  (LogicalOrOp, _, _)           -> evalBop v1 OrOp v2

  (ModFnOp, VFloat a, VFloat b) ->
    let d = fromInteger (truncate $ a/b) in
      return (VFloat $ a-b*d)
  (ModFnOp, _, _)               -> evalBop v1 ModOp v2

  (AndOp, VBool b1, VBool b2)   -> return . VBool $ applyBinary (&&) (*) b1 b2
  (AndOp, VInt i1, VInt i2)     -> return . VInt $ i1 .&. i2
  (AndOp, VUInt i1, VUInt i2)   -> return . VUInt $ i1 .&. i2

  (OrOp, VBool b1, VBool b2)    -> return . VBool $ applyBinary (||) (\a b -> a + b + a*b) b1 b2
  (OrOp, VInt i1, VInt i2)      -> return . VInt $ i1 .|. i2
  (OrOp, VUInt i1, VUInt i2)    -> return . VUInt $ i1 .|. i2

  (XorOp, VBool b1, VBool b2)   -> return . VBool $ applyBinary (xor) (+) b1 b2
  (XorOp, VInt i1, VInt i2)     -> return . VInt $ i1 `xor` i2
  (XorOp, VUInt i1, VUInt i2)   -> return . VUInt $ i1 `xor` i2

  -- Differs from the specs (defined by uint, int arguments)
  (LShiftOp, VUInt i1, VUInt i2) -> let shiftL' a = shift a . fromIntegral  in
    return . VUInt $ applyBinary (shiftL') (sLShift) i1 i2
  (RShiftOp, VUInt i1, VUInt i2) -> let shiftR' a = shift a . fromIntegral . negate  in
    return . VUInt $ applyBinary (shiftR') (sRShift) i1 i2

  -- Differs from the specs (defined by uint, int arguments)
  (LRotOp, VUInt i1, VUInt i2) -> let rotateL' a = rotateL a . fromIntegral  in
    return . VUInt $ applyBinary (rotateL') (sLRot) i1 i2
  (RRotOp, VUInt i1, VUInt i2) -> let rotateR' a = rotateR a . fromIntegral  in
    return . VUInt $ applyBinary (rotateR') (sRRot) i1 i2

  (EqOp, VBool b1, VBool b2)    -> return . VBool $ applyBinary (==) (\a b -> 1 + a + b) b1 b2
  (EqOp, VInt i1, VInt i2)      -> return . VBool $ applyBinary (==) (sEq) i1 i2
  (EqOp, VUInt i1, VUInt i2)    -> return . VBool $ applyBinary (==) (sEq) i1 i2
  (EqOp, VFloat f1, VFloat f2)  -> return . VBool . Concrete $ f1 == f2
  (EqOp, VCmplx c1, VCmplx c2)  -> return . VBool . Concrete $ c1 == c2

  (NEqOp, VBool b1, VBool b2)    -> return . VBool $ applyBinary (/=) (\a b -> a + b) b1 b2
  (NEqOp, VInt i1, VInt i2)      -> return . VBool $ applyBinary (/=) (sNEq) i1 i2
  (NEqOp, VUInt i1, VUInt i2)    -> return . VBool $ applyBinary (/=) (sNEq) i1 i2
  (NEqOp, VFloat f1, VFloat f2)  -> return . VBool . Concrete $ f1 /= f2
  (NEqOp, VCmplx c1, VCmplx c2)  -> return . VBool . Concrete $ c1 /= c2

  (LTOp, VBool b1, VBool b2)    -> return . VBool $ applyBinary (<) (\a b -> (1+a)*b) b1 b2
  (LTOp, VInt i1, VInt i2)      -> return . VBool $ applyBinary (<) (sLT) i1 i2
  (LTOp, VUInt i1, VUInt i2)    -> return . VBool $ applyBinary (<) (sLT) i1 i2
  (LTOp, VFloat f1, VFloat f2)  -> return . VBool . Concrete $ f1 < f2

  (LEqOp, VBool b1, VBool b2)    -> return . VBool $ applyBinary (<=) (\a b -> 1 + a*(1+b)) b1 b2
  (LEqOp, VInt i1, VInt i2)      -> return . VBool $ applyBinary (<=) (sLEq) i1 i2
  (LEqOp, VUInt i1, VUInt i2)    -> return . VBool $ applyBinary (<=) (sLEq) i1 i2
  (LEqOp, VFloat f1, VFloat f2)  -> return . VBool . Concrete $ f1 <= f2

  (GTOp, VBool b1, VBool b2)    -> return . VBool $ applyBinary (>) (\a b -> a*(1+b)) b1 b2
  (GTOp, VInt i1, VInt i2)      -> return . VBool $ applyBinary (>) (sGT) i1 i2
  (GTOp, VUInt i1, VUInt i2)    -> return . VBool $ applyBinary (>) (sGT) i1 i2
  (GTOp, VFloat f1, VFloat f2)  -> return . VBool . Concrete $ f1 > f2

  (GEqOp, VBool b1, VBool b2)    -> return . VBool $ applyBinary (>=) (\a b -> 1 + (1+a)*b) b1 b2
  (GEqOp, VInt i1, VInt i2)      -> return . VBool $ applyBinary (>=) (sGEq) i1 i2
  (GEqOp, VUInt i1, VUInt i2)    -> return . VBool $ applyBinary (>=) (sGEq) i1 i2
  (GEqOp, VFloat f1, VFloat f2)  -> return . VBool . Concrete $ f1 >= f2

  (PlusOp, VBool b1, VBool b2)    -> return . VBool $ applyBinary (xor) (+) b1 b2
  (PlusOp, VInt i1, VInt i2)      -> return . VInt $ applyBinary (+) (+) i1 i2
  (PlusOp, VUInt i1, VUInt i2)    -> return . VUInt $ applyBinary (+) (+) i1 i2
  (PlusOp, VFloat f1, VFloat f2)  -> return . VFloat $ f1 + f2
  (PlusOp, VCmplx c1, VCmplx c2)  -> return . VCmplx $ c1 + c2

  (MinusOp, VBool b1, VBool b2)    -> return . VBool $ applyBinary (xor) (+) b1 b2
  (MinusOp, VInt i1, VInt i2)      -> return . VInt $ applyBinary (-) (-) i1 i2
  (MinusOp, VUInt i1, VUInt i2)    -> return . VUInt $ applyBinary (-) (-) i1 i2
  (MinusOp, VFloat f1, VFloat f2)  -> return . VFloat $ f1 - f2
  (MinusOp, VCmplx c1, VCmplx c2)  -> return . VCmplx $ c1 - c2

  (TimesOp, VBool b1, VBool b2)    -> return . VBool $ applyBinary (&&) (*) b1 b2
  (TimesOp, VInt i1, VInt i2)      -> return . VInt $ applyBinary (*) (*) i1 i2
  (TimesOp, VUInt i1, VUInt i2)    -> return . VUInt $ applyBinary (*) (*) i1 i2
  (TimesOp, VFloat f1, VFloat f2)  -> return . VFloat $ f1 * f2
  (TimesOp, VCmplx c1, VCmplx c2)  -> return . VCmplx $ c1 * c2

  (DivOp, VInt i1, VInt i2)      -> return . VInt $ applyBinary (quot) (sQuot) i1 i2
  (DivOp, VUInt i1, VUInt i2)    -> return . VUInt $ applyBinary (quot) (sQuot) i1 i2
  (DivOp, VFloat f1, VFloat f2)  -> return . VFloat $ f1 / f2
  (DivOp, VCmplx c1, VCmplx c2)  -> return . VCmplx $ c1 / c2

  (ModOp, VInt i1, VInt i2)      -> return . VInt $ applyBinary (rem) (sMod) i1 i2
  (ModOp, VUInt i1, VUInt i2)    -> return . VUInt $ applyBinary (rem) (sMod) i1 i2
  (ModOp, VFloat f1, VFloat f2)  -> return . VFloat $ f1 - f2 * fromIntegral (floor $ f1 / f2)

  (PowOp, VInt i1, VInt i2)      -> return . VInt $ applyBinary (^) (sPow) i1 i2
  (PowOp, VUInt i1, VUInt i2)    -> return . VUInt $ applyBinary (^) (sPow) i1 i2
  (PowOp, VFloat f1, VFloat f2)  -> return . VFloat $ f1 ** f2
  (PowOp, VCmplx c1, VCmplx c2)  -> return . VCmplx $ c1 ** c2

  (ConcatOp, VLocList l1, VLocList l2) -> return . VLocList $ l1 ++ l2
  (ConcatOp, VUInt l1, VUInt l2) -> error "Unsupported creg concatenation"

  _  -> error $ "Bad operands to binary operator: " ++ show v1 ++ " " ++ show op ++ " " ++ show v2

-- | Evaluates modular exponentiation
evalModExp :: Value -> Value -> Value -> Simulator Value
evalModExp a b c = case (a, b, c) of
  (VInt (Concrete i1), VInt (Concrete i2), VInt (Concrete i3)) ->
    return . VInt . Concrete $ (i1 ^ i2) `rem` i3
  (VUInt (Concrete i1), VUInt (Concrete i2), VUInt (Concrete i3)) ->
    return . VUInt . Concrete $ (i1 ^ i2) `rem` i3
  (VInt i1, VInt i2, VInt i3)       ->
    let si1 = toSymbolic i1
        si2 = toSymbolic i2
        si3 = toSymbolic i3
    in
      return . VInt . Symbolic $ sModExp si1 si2 si3
  (VUInt i1, VUInt i2, VUInt i3)    ->
    let si1 = toSymbolic i1
        si2 = toSymbolic i2
        si3 = toSymbolic i3
    in
      return . VUInt . Symbolic $ sModExp si1 si2 si3
  (VFloat f1, VFloat f2, VFloat f3) ->
    let interm = f1 ** f2 in
      return . VFloat $ interm - f3 * fromIntegral (floor $ interm / f3)
    
  
-- | Simulates a declaration
simDecl :: Decl ElaboratedType -> Simulator ()
simDecl decl = case decl of
  DIO _ name typ -> simDecl (DVar name typ Nothing False)

  DVar vid typ maybeExpr True -> do
      typ <- evalType typ
      val <- evalExpr 1 $ fromJust maybeExpr
      declare True vid typ val

  DVar vid typ (Just expr) False -> do
      typ <- evalType typ
      val <- evalExpr 1 expr
      declare False vid typ val

  DVar vid typ Nothing False -> do
      typ <- evalType typ
      val <- initializeVar vid typ
      declare False vid typ val

  DDef did dparams dreturns dbody -> do
    dreturns' <- mapM evalType dreturns
    dparams'  <- traverse (\(a, x) -> (,) a <$> evalType x) dparams
    --summary   <- case all (isSymbolic . snd) dparams' of
    --  True  -> Just <$> compileDef dparams' dbody dreturns'
    --  False -> return Nothing
    --declare True did (TProc (map snd dparams') dreturns') (VProc dparams' dreturns' dbody summary)
    declare True did (TProc (map snd dparams') dreturns') (VProc dparams' dreturns' dbody Nothing)

  DGate gid gparams gqargs gbody -> do
    let params = zip gparams (repeat $ TFloat Nothing) ++
                 zip gqargs (repeat TQBit)
    summary  <- case null gparams of
      True -> Just <$> compileGate [] [] (zip gqargs $ repeat TQBit) gbody
      False -> return Nothing
    declare True gid (TGate (length gparams) (length gqargs)) (VProc params Nothing gbody (fmap GateSummary summary))

  DExtern _ _ _ -> error "TODO"

  DAlias  _ _   -> error "TODO"

-- | Simulates a block of statements which may return
seqStmts :: [Simulator (Maybe Value)] -> Simulator (Maybe Value)
seqStmts []     = return Nothing
seqStmts (s:ss) = do
  ret <- s
  case ret of
    Nothing -> seqStmts ss
    Just r  -> return ret

-- | Simulate a statement
simStmt :: SBool Var -> Stmt ElaboratedType -> Simulator (Maybe Value)
simStmt p stmt = case stmt of
  SSkip _                    -> return Nothing
  SInclude _ _               -> return Nothing
  SBarrier _ _               -> return Nothing
  SPragma _ _                -> return Nothing

  SBlock _ stmts             -> do
    openScope
    ret <- seqStmts $ map (simStmt p) stmts
    closeScope
    --simplifyEnv
    return ret

  SWhile _ cond stmt         -> error "While loops currently unsupported"

  SIf _ cond stmtT stmtE     -> do
    q <- evalExpr p cond
    case q of
      VBool (Concrete b) -> if b then simStmt p stmtT else simStmt p stmtE
      VBool (Symbolic b) -> do
        simStmt (p*b) stmtT
        simStmt (p*(1+b)) stmtE
  
  SFor _ (id, typ) expr stmt -> do
    v <- evalExpr p expr
    ty <- evalType typ
    case v of
      VList list -> do
        let iter val = declare False id ty val >> simStmt p stmt
        openScope
        ret <- seqStmts $ map iter list
        closeScope
        return ret
      _          -> error "Fatal: couldn't reduce for loop to a list"

  SReset _ (EVar _ id)       -> do
    binding <- searchBinding id
    case binding of
      VLoc l      -> resetQ p l
      VLocList ls -> mapM_ (resetQ p) ls
    return Nothing

  SDeclare _ decl -> if p == 1 then
                       simDecl decl >> return Nothing
                     else
                       error "invalid stmt in symbolic branch"

  SAssign _ ap expr -> do
    ap' <- evalAP p ap
    let root = case ap' of
          LID v      -> v
          LSlice v _ -> v
    expr'   <- evalExpr p expr
    binding <- searchBinding root
    assignL p binding ap' expr'
    return Nothing

  SGateCall _ mods gid cs qs -> do
    cs'  <- mapM (evalExpr p) cs
    qs'  <- concat <$> mapM (evalAP p >=> resolveLoc) qs
    mod' <- evalModifiers mods
    gate <- generateGateSummary gid cs'
    applyBlock p qs' (toDualRail $ mod' gate)
    return Nothing
      
  SAnnotated _ annots stmt   -> simAnnotated p annots stmt

  SReturn _ (Just e)         -> liftM Just $ evalExpr p e
  SReturn _ Nothing          -> return $ Just VUnit
  SExpr _ expr               -> evalExpr p expr >> return Nothing

-- | Simulates a program
simProg :: Prog ElaboratedType -> Simulator (Maybe Value)
simProg (Prog _ stmts) = seqStmts $ map (simStmt 1) stmts

{-----------------------------
 Specifications
 -----------------------------}

-- | Adds a list of ghost variables to the ghost environment
addGhosts :: [ID] -> Simulator ()
addGhosts vs = modify $ \env -> env { ghosts = go (ghosts env) } where
  go (x:xs) = (vs ++ x) : xs

-- | Primes all the ghost variables in a path sum
primeGhosts :: Pathsum DMod2 -> Simulator (Pathsum DMod2)
primeGhosts ps = do
  ghostVars <- concat <$> gets ghosts
  let primer var = case var of
        FVar v | v `elem` ghostVars -> FVar $ v ++ "'"
        _                           -> var
  return $ ps { phasePoly = rename primer (phasePoly ps),
                outVals   = map (rename primer) (outVals ps) }

-- | Preprocesses an assertion to hoist all declarations
ppAsst :: Bool -> Assertion ElaboratedType -> Simulator (Assertion ElaboratedType)
ppAsst quantum asst = do
  heapVal' <- mapM (\(ap, expr) -> ppSpec quantum expr >>= \expr' -> return (ap,expr')) $ heapVal asst
  return $ asst { heapVal = heapVal' }

-- | Preprocesses a specification to hoist all declarations
ppSpec :: Bool -> Expr ElaboratedType -> Simulator (Expr ElaboratedType)
ppSpec quantum expr = case expr of
  ECast a t e  -> ppSpec quantum e >>= return . ECast a t
   
  EMeasure a e -> ppSpec quantum e >>= return . EMeasure a

  EIndex a x i -> do
    x' <- ppSpec quantum x
    i' <- ppSpec quantum i
    return $ EIndex a x' i'

  ESet a l     -> do
    l' <- mapM (ppSpec quantum) l
    return $ ESet a l' 

  ESlice a start step stop -> do
    start' <- ppSpec quantum start
    stop'  <- ppSpec quantum stop
    step'  <- maybe (return Nothing) (liftM Just . (ppSpec quantum)) step
    return $ ESlice a start' step' stop'

  EUOp a uop e -> ppSpec quantum e >>= return . EUOp a uop

  EBOp a e1 bop e2 -> do
    e1' <- ppSpec quantum e1
    e2' <- ppSpec quantum e2
    return $ EBOp a e1' bop e2'

  ECall a id args -> mapM (ppSpec quantum) args >>= return . ECall a id

  EVarDec a id typ -> do
    typ' <- evalType typ
    val <- initializeVar id typ'
    declare False id typ' val
    when quantum $ addGhosts (expandVars [val])
    return $ EVar a id

  Ket a e -> ppSpec quantum e >>= return . Ket a

  Fun a params e -> ppSpec quantum e >>= return . Fun a params

  Sum a params e -> ppSpec quantum e >>= return . Sum a params

  Tensor a e1 e2 -> do
    e1' <- ppSpec quantum e1
    e2' <- ppSpec quantum e2
    return $ Tensor a e1' e2'

  Compose a e1 e2 -> do
    e1' <- ppSpec quantum e1
    e2' <- ppSpec quantum e2
    return $ Compose a e1' e2'

  Dagger a e -> ppSpec quantum e >>= return . Dagger a

  _ -> return expr
  
-- | Evaluates a specification expression
evalSpec :: Expr ElaboratedType -> Simulator (Pathsum DMod2)
evalSpec expr = case expr of
  Ket _ subexpr -> do
    subexpr <- evalExpr 1 subexpr
    case (subexpr, typeof expr) of
      (VBool b, TQBit)    -> return $ basis [toSymbolic b]
      (VUInt ui, TQReg n) ->
        let bits = unWrap $ setWidth (toSymbolic ui) (fromInteger n) in
          return $ basis bits
      _ -> error $ "evalSpec: unexpected result type: " ++ show subexpr ++ " : " ++ show (typeof expr)

  Fun _ params expr -> do
    params' <- mapM (\(id, Just ty) -> evalType ty >>= \ty -> return (id, ty)) params
    vals    <- mapM (\(id, ty) -> initializeVar id ty) params'
    openScope
    declareParams params' vals
    ps <- evalSpec expr
    closeScope
    return $ bind (expandVars vals) ps

  Sum _ params expr -> do
    params' <- mapM (\(id, Just ty) -> evalType ty >>= \ty -> return (id, ty)) params
    vals    <- mapM (\(id, ty) -> initializeVar id ty) params'
    openScope
    declareParams params' vals
    ps <- evalSpec expr
    closeScope
    return $ sumover (expandVars vals) ps

  Tensor _ e1 e2 -> do
    e1' <- evalSpec e1
    e2' <- evalSpec e2
    return $ e1' <> e2'

  Compose _ e1 e2 -> do
    e1' <- evalSpec e1
    e2' <- evalSpec e2
    return $ e1' .> e2'

  Dagger _ e -> do
    e' <- evalSpec e
    return $ dagger e'

  EUOp _ ExpOp a    -> do
    a <- evalSpecExp a
    return $ Pathsum 0 0 0 0 (cast fromDyadic a) []

  EUOp _ SqrtOp a   -> error "Unimplemented"

  EUOp _ NegOp a  -> do
    a <- evalSpec a
    return $ a <> gPhase 1

  EBOp _ a PlusOp b -> do
    a <- evalSpec a
    b <- evalSpec b
    return $ a + b

  EBOp _ a MinusOp b -> do
    a <- evalSpec a
    b <- evalSpec b
    return $ a * b

  EBOp _ a DivOp b   -> error "Unimplemented"

  EBOp _ a PowOp b   -> error "Unimplemented"
    
  _ -> error $ "evalSpec: unexpected expression " ++ prettyPrintExpr expr

-- | Evaluates an exponential in a specification as a phase polynomial
evalSpecExp :: Expr ElaboratedType -> Simulator (PseudoBoolean Var DyadicRational)
evalSpecExp e = case e of
  EPi _        -> return $ 1

  ECast _ t e  -> evalSpecExp e

  EBOp t a PlusOp b -> do
    v1 <- evalSpecExp a
    v2 <- evalSpecExp b
    return $ v1 + v2

  EBOp t a TimesOp b -> do
    v1 <- evalSpecExp a
    v2 <- evalSpecExp b
    return $ v1 * v2

  EBOp t a MinusOp b -> do
    v1 <- evalSpecExp a
    v2 <- evalSpecExp b
    return $ v1 - v2

  -- Evaluates the denominator to an integer
  EBOp t a DivOp b -> do
    v1 <- evalSpecExp a
    v2 <- evalExpr 1 b
    let v2' = toDenom v2
    return $ scale v2' v1

  ECall _ id args -> error "Unimplemented"

  _ -> liftM liftValue $ evalExpr 1 e

  where liftValue val = case val of
          VBool (Concrete b)  -> constant (if b then 1 else 0)
          VBool (Symbolic b)  -> lift b
          VUInt (Concrete ui) -> constant (fromInteger ui)
          VUInt (Symbolic ui) -> cast fromInteger $ toPolynomial ui
          VInt (Concrete ui)  -> constant (fromInteger ui)
          VInt (Symbolic ui)  -> cast fromInteger $ toPolynomial ui
          VFloat f            -> constant $ discretize $ Continuous f
          _                   -> error "Unexpected"
        toDenom v = case v of
          VUInt (Concrete ui) | popCount ui == 1 -> toDyadic (1 / (fromInteger ui))
          VInt (Concrete i)   | popCount i == 1  -> toDyadic (1 / (fromInteger i))

-- | Evaluates an annotation to a concrete heap state
simAnnotated :: SBool Var -> [Annotation ElaboratedType] -> Stmt ElaboratedType -> Simulator (Maybe Value)
simAnnotated p annots stmt = case (annots, stmt) of
  ([Triple pre post], SDeclare _ decl) -> do
    -- Run in a temporary environment
    outer <- get
    sum <- liftIO $ evalStateT (checkDecl pre post decl) (globalCtx outer)
    simDecl decl
    case (decl, sum) of
      (DDef { }, Just sum) -> addSummary (declID decl) sum
      _  -> return ()
    return Nothing
  ([Assert a], SWhile _ cond body) ->
    simWhileWithInv p a cond body
  ([Assert a], _) -> do
    checkAssertion' a (predicate p)
    simStmt p stmt

-- | Verifies a procedure pre/post condition
checkDecl :: Assertion ElaboratedType ->
             Assertion ElaboratedType ->
             Decl ElaboratedType ->
             Simulator (Maybe Summary)
checkDecl pre post decl = case decl of
  DDef id params returns body -> do
    liftIO $ putStrLn $ "Verifying " ++ id ++ "..."
    returns' <- mapM evalType returns
    params'  <- traverse (\(a, x) -> (,) a <$> evalType x) params
    openProcScope
    mapM_ declareParam params
    sum <- checkStmt' returns' pre post body
    closeProcScope
    tmpSum <- generateSummary params' returns' pre post
    return $ Just tmpSum
  DGate id [] args body -> do
    liftIO $ putStrLn $ "Verifying " ++ id ++ "..."
    params'  <- traverse (\(a, x) -> (,) a <$> evalType x) $ zip args (repeat TQBit)
    openProcScope
    mapM_ declareParam $ zip args (repeat TQBit)
    sum <- checkStmt' Nothing pre post body
    closeProcScope
    tmpSum <- generateSummary params' Nothing pre post
    return $ Just tmpSum
  _ -> return Nothing
  where declareParam (id, typ) = do
          typ <- evalType typ
          val <- initializeVar id typ
          declare False id typ val
  
-- | Verifies a loop & executes it
simWhileWithInv :: SBool Var ->
                   Assertion ElaboratedType ->
                   Expr ElaboratedType ->
                   Stmt ElaboratedType ->
                   Simulator (Maybe Value)
simWhileWithInv p inv cond body = do
  liftIO $ putStrLn $ "Verifying loop"

  outer <- get

  --runLocal (showAsst inv)

  -- Check the invariant
  (res, _) <- checkAssertion' inv (predicate p)

  liftIO $ putStrLn $ "Satisfies invariant? " ++ show res

  -- Generate the initial state
  reinitialize outer

  -- Apply the invariant
  mapM evalPre (heapVal inv)

  -- Evaluate refinements
  refinements  <- concatRefs <$> mapM (fmap toBool . evalExpr 1) (cond:guards inv) 
  refinements' <- primeGhosts refinements
  let guard = refinements <> refinements'

  -- Apply refinments
  modify $ \env -> env { qheap = guard <> qheap env }
  simplifyEnv

  -- Simulate the body
  ret <- simStmt p body

  simplifyEnv
  -- Check the invariant
  (res', _) <- checkAssertion' inv guard

  -- Generate the final state
  reinitialize outer

  -- Apply the invariant
  mapM evalPre (heapVal inv)

  -- Apply the exit guard
  exitCond  <- (predicate . (1 + )) <$> (fmap toBool . evalExpr 1) cond
  exitCond' <- primeGhosts exitCond
  modify $ \env -> env { qheap = exitCond <> exitCond' <> qheap env }
  simplifyEnv

  case res && res' of
    True -> do
      liftIO $ putStrLn $ "  Success"

    False -> do
      liftIO $ putStrLn $ "  Failed"

  return ret

  where reinitialize env = do
          put $ env { qheap = identity 0, active = [], fresher = Map.empty }
          mapM_ reinitializeFrame $ reverse $ active env

        reinitializeFrame fr = do
          openScope
          mapM_ reinitializeDecl $ Map.toList fr
          
        reinitializeDecl (id, bnd) = do
          let typ = boundType bnd
          val <- initializeVar id typ
          declare False id typ val
          --updateEnv id val

        evalPre (ap,expr) = case isQuantum (typeof $ head ap) of
          False -> do
              expr' <- ppSpec False expr
              simStmt 1 $ SAssign (pureType TUnit) (head ap) expr'
              return ()
          True  -> do
              ps   <- ppSpec True expr >>= evalSpec
              ps'  <- conjugate <$> primeGhosts ps
              locs <- concat <$> mapM (evalAP 1 >=> resolveLoc) ap
              assignQ locs ps ps'

        assignQ locs ps ps' = do
          heap <- gets qheap
          let heap' = applyOn (overwrite' ps) (map prime locs) $
                      applyOn (overwrite' ps') (map dual locs) heap
          modify $ \env -> env { qheap = heap' }

        concatRefs = foldr (<>) (identity 0) . map predicate

        toBool (VBool b) = toSymbolic b
        toBool _         = error "Unexpected: non-Boolean value in guard"
          
-- | Verifies a statement pre/post condition
checkStmt :: Maybe Type ->
             Assertion ElaboratedType ->
             Assertion ElaboratedType ->
             Stmt ElaboratedType ->
             Simulator (Maybe (Pathsum DMod2))
checkStmt returns pre post stmt = do
  start <- liftIO $ getCPUTime

  -- Generate the initial state
  mapM evalPre (heapVal pre)

  -- Evaluate refinements
  refinements  <- concatRefs <$> mapM (fmap toBool . evalExpr 1) (guards pre)
  refinements' <- primeGhosts refinements
  let guard = refinements <> refinements'

  -- Apply refinments
  modify $ \env -> env { qheap = guard <> qheap env }
  simplifyEnv

  -- Collect the variables involved in the initial state
  ivars <- collectFVars 

  -- Simulate the body
  ret <- simStmt 1 stmt
  case ret of
    Just v  -> declare False "ret" (fromMaybe TUnit returns) v
    Nothing -> return ()

  -- Sum out the temporary classical values
  sumTemporaries ivars

  -- Check the final state
  (res, count) <- checkAssertion post guard

  middle <- liftIO $ getCPUTime

  case res of
    True -> do
      end <- liftIO $ getCPUTime
      liftIO $ putStrLn $ "  Success (" ++
                          (format start middle end count) ++ ")"
      return Nothing
    False -> do
      end <- liftIO $ getCPUTime
      liftIO $ putStrLn $ "  Failed (" ++
                          (format start middle end count) ++ ")"
      return Nothing

  where evalPre (ap,expr) = case isQuantum (typeof $ head ap) of
          False -> do
              expr' <- ppSpec False expr
              simStmt 1 $ SAssign (pureType TUnit) (head ap) expr'
              return ()
          True  -> do
              ps   <- ppSpec True expr >>= evalSpec
              ps'  <- conjugate <$> primeGhosts ps
              locs <- concat <$> mapM (evalAP 1 >=> resolveLoc) ap
              assignQ locs ps ps'

        assignQ locs ps ps' = do
          heap <- gets qheap
          let heap' = applyOn (overwrite' ps) (map prime locs) $
                      applyOn (overwrite' ps') (map dual locs) heap
          modify $ \env -> env { qheap = heap' }

        format s m e c =
          let t1 = formatFloatN ((fromIntegral $ m - s) / 10^12) 6
              t2 = formatFloatN ((fromIntegral $ e - m) / 10^12) 6
          in
            t1 ++ "/" ++ t2 ++ "/" ++ show c

        toBool (VBool b) = toSymbolic b
        toBool _         = error "Unexpected: non-Boolean value in guard"

        concatRefs = foldr (<>) (identity 0) . map predicate

        collectFVars = do
          (ps, _, _) <- gets compress
          return $ freeVars ps

        sumTemporaries vars = modify $ \env -> env { qheap = go (qheap env) }
          where go ps = sumover (freeVars ps \\ vars) ps
  
-- | Compiles a triple to a path sum
generateSummary :: [(ID, Type)] ->
                   Maybe Type ->
                   Assertion ElaboratedType ->
                   Assertion ElaboratedType ->
                   Simulator Summary
generateSummary params returns preA postA = do
  let pre  = heapVal preA
  let post = heapVal postA
  -- Generate an initial state and save the environment
  outer <- get
  put $ globalCtx outer
  let params' = case returns of
        Nothing -> params
        Just ty -> params ++ [("ret", ty)]

  -- Initialize the state
  let (qargs, cargs) = partition (isQuantum . snd) $ params'
  mapM_ initializeQuantum qargs
  mapM_ initializeClassical cargs

  pre'  <- mapM ppAssert pre
  post' <- mapM ppAssert post

  baseEnv <- get

  -- Specialize the state to the precondition
  preSt  <- liftIO $ qheap <$> execStateT (mapM_ evalAssert pre') baseEnv
  postSt <- liftIO $ qheap <$> execStateT (mapM_ evalAssert post') baseEnv

  put outer

  return . DefSummary $ applySummary (grind $ sumAll $ dagger preSt .> postSt)
  
  where ppAssert (ap,expr) = case isQuantum (typeof $ head ap) of
          False -> do
              expr' <- ppSpec False expr
              return (ap, expr')
          True  -> do
              expr' <- ppSpec True expr
              return (ap, expr')

        evalAssert (ap,expr) = case isQuantum (typeof $ head ap) of
          False -> do
              let n = getWidth $ typeof $ head ap
              expr' <- ppSpec False expr
              ap'   <- evalAP 1 $ head ap
              simStmt 1 $ SAssign (pureType TUnit) (head ap) expr'
              expr'' <- evalExpr 1 expr'
              setCPath n ap' expr''
              return ()
          True  -> do
              ps   <- ppSpec True expr >>= evalSpec
              ps'  <- conjugate <$> primeGhosts ps
              locs <- concat <$> mapM (evalAP 1 >=> resolveLoc) ap
              assignQ locs ps ps'

        initializeQuantum (id, ty) = case ty of
          TQBit -> do
            n <- heapWidth
            modify $ \env -> env { qheap = qheap env <> ket [ofVar id, ofVar (id++"'")] }
            declare False id ty $ VLoc n
          TQReg m -> do
            n <- heapWidth
            let m' = fromIntegral m
            let idxPair i = [ofVar (index id i), ofVar (index (id++"'") i)]
            modify $ \env -> env { qheap = qheap env <> ket (concatMap idxPair [0..m-1]) }
            declare False id ty $ VLocList [n..n+m'-1]
            
        initializeClassical (id, ty) = do
          n <- gets $ outDeg . qheap
          let width = getWidth ty
          let bits = [ofVar (FVar $ index id $ toInteger i) | i <- [0..width - 1]]
          modify $ \env -> env { qheap = qheap env <> basis bits }
          declare False id ty $ formatBits ty bits

        setCPath n ap expr =
          let id   = getID ap
              ids  = [index id (toInteger i) | i <- [0..n-1]]
              bits = getBits n expr
          in
            modify $ \env -> env { qheap = foldr equate (qheap env) (zip ids bits) }

        getID (LID id)     = id
        getID (LSlice id _) = id

        equate (loc, b) = (predicate (ofVar (FVar loc) + b + 1) <>)

        assignQ locs ps ps' = do
          heap <- gets qheap
          let heap' = applyOn (overwrite' ps) (map prime locs) $
                      applyOn (overwrite' ps') (map dual locs) heap
          modify $ \env -> env { qheap = heap' }

        applySummary summ p vals = do
          let (qs, cs) = partition (isQuantum . snd . fst) $ zip params vals
          origPS <- gets qheap
          let d = outDeg origPS

          -- Tensor on the classical arguments
          let csret = case returns of
                Nothing -> cs
                Just ty -> cs ++ [(("ret", ty), VInt $ Concrete 0)]
          let ps = flip (foldl insertArg) csret origPS

          -- Calculate indicies
          let qloc = foldr collectIdx [] qs
          let qidx = concatMap (\i -> [prime i, dual i]) qloc
          let cidx = [d..outDeg ps - 1]

          -- Apply the summary
          let ps' = applyPControlled summ p (qidx ++ cidx) ps

          -- Grab the return
          let (ps'', ret) = peelReturn d ps'

          -- Apply the update and return
          modify $ \env -> env { qheap = ps'' }

          simplifyEnv
          return ret

        insertArg ps ((id, ty), val) =
          let bits = getBits (fromInteger $ getWidth ty) val in
            ps { outDeg = outDeg ps + length bits,
                 outVals = outVals ps ++ bits }

        peelReturn d ps =
          let trim = ps { outDeg = d, outVals = take d (outVals ps) }
              ret  = case returns of
                Nothing -> VUnit
                Just ty ->
                  let bits = reverse . take (getWidth ty) . reverse $ outVals ps in
                    formatBits ty bits
          in
            (trim, ret)

        getBits n val = case val of
          VBool b  -> [toSymbolic b]
          VUInt ui -> unWrap $ setWidth (toSymbolic ui) n
          VInt i   -> unWrap $ setWidth (toSymbolic i) n
          _        -> error "Unexpected"

        getWidth ty = fromInteger $ case ty of
          TBool           -> 1
          TBit            -> 1
          TCReg j         -> j
          TUInt (Just j)  -> j
          TInt (Just j)   -> j
          TAngle (Just j) -> j
          _               -> error "Unexpected"

        collectIdx ((id, ty), val) = case val of
          VLoc i      -> (i:)
          VLocList is -> (is ++)
          _           -> error "Unexpected"

        formatBits ty val = case (ty, val) of
          (TBool,   [b]) -> VBool $ Symbolic b
          (TBit,    [b]) -> VBool $ Symbolic b
          (TCReg _, xs)  -> VUInt $ Symbolic $ SBits xs
          (TUInt _, xs)  -> VUInt $ Symbolic $ SBits xs
          (TAngle _, xs) -> VUInt $ Symbolic $ SBits xs
          (TInt _, xs)   -> VInt $ Symbolic $ SBits xs
          _              -> error "Unexpected"

-- | Verifies a procedure pre/post condition
checkAssertion :: Assertion ElaboratedType -> Pathsum DMod2 -> Simulator (Bool, Int)
checkAssertion asst ctx = do
  
  env <- get
  -- Assertion-local names and constraints must not escape into simulation.
  liftIO $ evalStateT check env

  where check = do
          -- Hide any exposed path variables
          (gs, ga) <- reifyStore =<< gets globals
          (as, aa) <- mapAndCollect reifyStore =<< gets active
          (is, ia) <- mapAndCollect (mapAndCollect reifyStore) =<< gets inactive
          modify $ \env -> env { globals = gs, active = as, inactive = is }
          let aliases = ga ++ aa ++ ia

          -- Generate the quantum indices and associated states
          (qidx, pps) <- unzip <$> mapM evalHeap (heapVal asst)

          -- Prepare the symbolic assertion state
          let initPS = ctx <> basis (replicate (length $ guards asst) 1)
              specPS = grind $ foldr (<>) initPS . map (uncurry interleave) $ pps

          -- Calculate the final guards
          guards <- mapM (fmap toBool . evalExpr 1) $ guards asst

          -- Prepare the final state
          statePS <- formatResult (concat qidx)

          -- Project out unused classical states and check equivalence
          let unused = aliases \\ freeVars specPS
          return $ traceEquals specPS (grind $ sumover unused statePS) guards

        mapAndCollect f xs = do
          (ys, names) <- unzip <$> mapM f xs
          return (ys, concat names)

        reifyStore store = do
          bs <- mapM reifyBinding store
          return (fmap fst bs, concatMap snd $ Map.elems bs)

        reifyBinding binding = do
          (value, names) <- reifyValue (boundVal binding)
          return (binding { boundVal = value }, names)

        reifyValue (VList values) = do
          (values', names) <- mapAndCollect reifyValue values
          return (VList values', names)
        reifyValue value = case symbolicVal value of
          Nothing -> return (value, [])
          Just bits -> do
            (bits', names) <- mapAndCollect reifyBit bits
            return (updateSymbolic value bits', names)

        reifyBit bit
          | any isPath (Set.toList $ vars bit) = do
              name <- freshen "#assertion"
              -- Classical observations share one name across ket and bra;
              -- they must not be registered as quantum ghosts.
              let observed = ofVar (FVar name)
              -- applyPredicate preserves the meaning of heap-owned PVars.
              modify $ \env -> env {
                qheap = applyPredicate (1 + observed + bit) (qheap env) }
              return (observed, [name])
          | otherwise = return (bit, [])
        isPath (PVar _) = True
        isPath _ = False

        evalHeap (aps, expr) = do
          ps   <- specToPS expr
          ps'  <- conjugate <$> primeGhosts ps
          locs <- concat <$> mapM (evalAP 1 >=> resolveLoc) aps
          return (locs, (ps,ps'))

        toBool (VBool b) = toSymbolic b
        toBool _         = error "Unexpected: non-Boolean value in guard"

        permute xs ps =
          let st   = outVals ps
              pref = concatMap (\i -> [st!!(prime i), st!!(dual i)]) xs
              suff = [x | (i,x) <- zip [0..] st, (i `div` 2) `notElem` xs]
          in
            ps { outVals = pref ++ suff }

        truncate n ps =
          let qubits = [n..outDeg ps `div` 2-1] in
            traceMany [(prime i, dual i) | i <- qubits] ps

        interleave ps ps' = ps'' { outVals = st } where
          n    = outDeg ps
          ps'' = ps <> ps'
          st   = map ((outVals ps'')!!) . concatMap (\i -> [i,n+i]) $ [0..n-1]

        formatResult llst = do
          qPS <- truncate (length llst) <$> (permute llst) <$> gets qheap
          return $ qPS

-- | Encapsulates all path variables visible on the store
encapsulateP :: Simulator ([ID])
encapsulateP = do
  (gs, ga) <- reifyStore =<< gets globals
  (as, aa) <- mapAndCollect reifyStore =<< gets active
  (is, ia) <- mapAndCollect (mapAndCollect reifyStore) =<< gets inactive

  modify $ \env -> env { globals = gs, active = as, inactive = is }

  return $ ga ++ aa ++ ia

  where mapAndCollect f xs = do
          (ys, names) <- unzip <$> mapM f xs
          return (ys, concat names)

        reifyStore store = do
          bs <- mapM reifyBinding store
          return (fmap fst bs, concatMap snd $ Map.elems bs)

        reifyBinding binding = do
          (value, names) <- reifyValue (boundVal binding)
          return (binding { boundVal = value }, names)

        reifyValue (VList values) = do
          (values', names) <- mapAndCollect reifyValue values
          return (VList values', names)
        reifyValue value = case symbolicVal value of
          Nothing -> return (value, [])
          Just bits -> do
            (bits', names) <- mapAndCollect reifyBit bits
            return (updateSymbolic value bits', names)

        reifyBit bit
          | any isPath (Set.toList $ vars bit) = do
              name <- freshen "#tmp#"
              let observed = ofVar (FVar name)
              modify $ \env -> env {
                qheap = applyPredicate (1 + observed + bit) (qheap env) }
              return (observed, [name])
          | otherwise = return (bit, [])

        isPath (PVar _) = True
        isPath _ = False

-- | Alternative procedure which checks equality by checking
--   whether for every value of free variables the inner product
--   of (normalized) a and b is 1. Requires that a or b is rank one
traceEquals :: Pathsum DMod2 -> Pathsum DMod2 -> [SBool Var] -> (Bool,Int)
traceEquals a b c = if (a' == b') then (True,0) else (tr == norm,0) where
  a' = dropScalar . reduce $ a <> basis (replicate (2 * (length c)) 1)
  b' = dropScalar . reduce $ b <> basis (concatMap (\a -> [a,a]) c)
  reduce x = let x' = canonicalizeKet . grind $ x in
    if x == x' then x else reduce x'
  tr    = grind $ sumover fv $ a' .> dagger b'
  normA = grind $ sumover fv $ traceAll a'
  normB = grind $ sumover fv $ traceAll b'
  norm  = grind $ normA <> normB
  fv    = union (freeVars a) (freeVars b)
  traceAll ps = ps .> tracer where
    tracer = foldr (<>) (identity 0) $ replicate (outDeg ps `div` 2) epsilon

-- | Generates a pure heap state from an assertion
psOfAssertion :: Assertion ElaboratedType -> Simulator ([Int], Pathsum DMod2, [SBool Var])
psOfAssertion asst = do
  (qidx, ps) <- unzip <$> mapM evalHeap (heapVal asst)
  guards     <- mapM (fmap toBool . evalExpr 1) (guards asst)
  return (concat qidx, foldr (<>) (identity 0) ps, guards)

  where evalHeap (aps, expr) = do
          ps   <- specToPS expr
          locs <- concat <$> mapM (evalAP 1 >=> resolveLoc) aps
          return (locs, ps)

        toBool (VBool b) = toSymbolic b
        toBool _         = error "Unexpected: non-Boolean value in guard"

-- | Verifies a statement pre/post condition
checkStmt' :: Maybe Type ->
             Assertion ElaboratedType ->
             Assertion ElaboratedType ->
             Stmt ElaboratedType ->
             Simulator (Maybe (Pathsum DMod2))
checkStmt' returns pre post stmt = do
  start <- liftIO $ getCPUTime

  -- Preprocess to add ghost variables
  pre'      <- ppAsst True pre
  post'     <- ppAsst True post
  
  -- Generate the initial state
  (qidx, inPS, inGuards) <- runLocal (psOfAssertion pre')

  -- Insert the initial state
  inPS'     <- conjugate <$> primeGhosts inPS
  assignQ qidx inPS inPS'

  -- Apply the guards
  let refs = foldMap predicate inGuards
  refs' <- primeGhosts refs
  modify $ \env -> env { qheap = refs <> refs' <> qheap env }
  simplifyEnv

  -- Collect the variables involved in the initial state for later
  allVars   <- collectFVars 

  -- Simulate the body
  ret <- simStmt 1 stmt
  case ret of
    Just v  -> declare False "ret" (fromMaybe TUnit returns) v
    Nothing -> return ()

  -- Sum out the temporary classical values
  sumTemporaries allVars

  middle <- liftIO $ ret `seq` getCPUTime

  -- Check the final state
  (res, count) <- runLocal $ checkAssertion' post' refs

  case res of
    True -> do
      end <- liftIO $ getCPUTime
      liftIO $ putStrLn $ "  Success (" ++
                          (format start middle end count) ++ ")"
      return Nothing
    False -> do
      end <- liftIO $ getCPUTime
      liftIO $ putStrLn $ "  Failed (" ++
                          (format start middle end count) ++ ")"
      return Nothing

  where assignQ locs ps ps' = do
          heap <- gets qheap
          let heap' = applyOn (overwrite' ps) (map prime locs) $
                      applyOn (overwrite' ps') (map dual locs) heap
          modify $ \env -> env { qheap = heap' }

        format s m e c =
          let t1 = formatFloatN ((fromIntegral $ m - s) / 10^12) 6
              t2 = formatFloatN ((fromIntegral $ e - m) / 10^12) 6
          in
            t1 ++ "/" ++ t2 ++ "/" ++ show c

        collectFVars = do
          (ps, _, _) <- gets compress
          return $ freeVars ps

        sumTemporaries vars = modify $ \env -> env { qheap = go (qheap env) }
          where go ps = sumover (freeVars ps \\ vars) ps

-- | Verifies a procedure pre/post condition
checkAssertion' :: Assertion ElaboratedType -> Pathsum DMod2 -> Simulator (Bool, Int)
checkAssertion' asst ctx = do
  -- Hide any exposed path variables
  aliases <- encapsulateP

  -- Collect the ghost context
  ghostVars <- concat <$> gets ghosts

  -- Generate the spec state
  (qidx, outPS, guards) <- runLocal (psOfAssertion asst)
  outPS'                <- conjugate <$> primeGhosts outPS
  ctx'                  <- primeGhosts ctx
  let outputs = basis $ replicate (2 * length guards) 1
  let specPS = reduce $ ctx <> ctx' <> interleave outPS outPS' <> outputs

  -- Prepare the final state
  let unused = aliases \\ freeVars outPS
  statePS <- liftM (reduce . sumover unused) $ formatResult qidx guards

  -- Early exit via a simple check
  if specPS == statePS
    then return (True, 0)
    else traceEquiv statePS specPS ghostVars

  where traceEquiv state spec gvars = do
          -- Collect the variable context
          let allVars = union (freeVars state) (freeVars spec)
          let storeVars = allVars \\ (gvars ++ map (++ "'") gvars)

          -- Compute the norms
          let normSpec  = sumover gvars $ traceAll $ unprime gvars spec
          let normState = sumover gvars $ traceAll $ unprime gvars state
          let normEq    = sumover storeVars $ normSpec <> normState

          -- Produce the projected state trace
          let vs       = gvars ++ map (++ "'") gvars ++ storeVars
          let normProj = sumover vs $ traceAll $ state .> dagger spec

          -- Check equivalence
          let a = grind normProj
          let b = grind normEq
          if a == b
            then return (True,0)
            else let (a',n) = simulate' a
                     (b',m) = simulate' b
                 in
                   return (a' == b', n+m)

        traceAll ps = ps .> tracer where
          tracer = mconcat $ replicate (outDeg ps `div` 2) epsilon

        permute xs ps =
          let st   = outVals ps
              pref = concatMap (\i -> [st!!(prime i), st!!(dual i)]) xs
              suff = [x | (i,x) <- zip [0..] st, (i `div` 2) `notElem` xs]
          in
            ps { outVals = pref ++ suff }

        truncate n ps =
          let qubits = [n..outDeg ps `div` 2-1] in
            traceMany [(prime i, dual i) | i <- qubits] ps

        interleave ps ps' = ps'' { outVals = st } where
          n   = outDeg ps
          ps'' = ps <> ps'
          st  = map ((outVals ps'')!!) . concatMap (\i -> [i,n+i]) $ [0..n-1]

        formatResult llst guards = do
          qPS <- truncate (length llst) <$> (permute llst) <$> gets qheap
          return $ qPS <> foldMap (\p -> basis [p,p]) guards

        reduce = dropScalar . go where
          go x = let x' = canonicalizeKet . grind $ x in
            if x == x' then x else go x'

        unprime vs ps =
          let go var = case var of
                FVar v ->
                  let (v',s) = splitAt (length v - 1) v in
                    if s == "'" && v' `elem` vs then FVar v' else FVar v
                _ -> var
          in
            ps { phasePoly = substMany (ofVar . go) (phasePoly ps),
                 outVals   = map (substMany (ofVar . go)) (outVals ps) }


-- | Runs a Simulator computation on a local copy of the environment
runLocal :: Simulator a -> Simulator a
runLocal comp = get >>= liftIO . (evalStateT comp)

-- | Temporary, for debugging
showAsst :: Assertion ElaboratedType -> Simulator ()
showAsst asst = do
  (idx, ps, _) <- psOfAssertion asst
  liftIO $ putStrLn $ "Assertion state: " ++ show ps
  liftIO $ putStrLn $ "Indices: " ++ show idx
  
-- | Translates a spec expression to a pathsum
specToPS :: Expr ElaboratedType -> Simulator (Pathsum DMod2)
specToPS = ppSpec True >=> evalSpec

{-----------------------------
 Testing
 -----------------------------}

-- | Convenience definition for testing
simulate :: Prog ElaboratedType -> IO ()
simulate prog = do
  (_,env) <- runStateT (simProg prog) initEnv
  return ()
  --printEnv' env
