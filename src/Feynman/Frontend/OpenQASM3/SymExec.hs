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
import Data.Maybe (fromJust)
import Data.Bits
import Data.List

import Control.Monad.State.Strict hiding (lift)

import Feynman.Core (ID, discretize, Angle(..))
import Feynman.Algebra.Base
import Feynman.Algebra.Pathsum.Balanced
import Feynman.Algebra.Polynomial.Multilinear
import Feynman.Algebra.SArith2

import Feynman.Frontend.OpenQASM3.Core
import Feynman.Frontend.OpenQASM3.TypeCheck hiding (Env, isConstant, openProcScope, closeProcScope, initEnv)

import qualified Feynman.Util.Unicode as U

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
            summary :: Maybe (Pathsum DMod2) }
  deriving (Show)

-- | LValues for assignment
data LValue =
    LID ID
  | LSlice ID [Integer] deriving (Show)

-- | Checks whether a given value is symbolic
isSymbolic :: Value -> Maybe [SBool Var]
isSymbolic v = case v of
  VInt  (Right si)  -> return (unWrap si)
  VUInt (Right sui) -> return (unWrap sui)
  VBool (Right sb)  -> return [sb]
  _                 -> Nothing

-- | Checks whether a given value is symbolic
isConcrete :: Value -> Bool
isConcrete v = case isSymbolic v of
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
type Simulator = SymExecM Identity

-- | Store type
type Store = Map ID Value

-- | Stack frames
type Frame = [Store]

-- | Execution environment
data SimEnv = SimEnv {
  globals  :: Store,
  inactive :: [Frame],      -- | Inactive stack frames
  active   :: Frame,        -- | Active stack frame
  qheap    :: Pathsum DMod2,
  fresher  :: Map ID Int    -- | Per-variable freshness
} deriving (Show)

-- Testing testing
test_frame1 = [Map.fromList [("a", VBool (Right $ ofVar $ PVar 0))]]
test_frame2 = [Map.fromList [("a", VBool (Right $ ofVar $ FVar "a"))]]
test_frame3 = [Map.fromList [("c", VFloat 2.0),
                             ("a", VBool (Right $ ofVar $ FVar "a"))]]
test_frame4 = [Map.fromList [("d", VInt $ Right (SBits [ofVar (FVar "x"), ofVar (FVar "y") + ofVar (PVar 1)]))]]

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

  absorb (id, val) (ps, ref) = case isSymbolic val of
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

        rule _ o (s,l) = updateSymbolic o (take l $ drop s $ outVals ps)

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

-- | Resolves an l-value to a location
resolveLoc :: LValue -> Simulator Int
resolveLoc lval = do
  binding <- searchBinding (getRoot lval)
  case (binding, lval) of
    (VLoc i, LID _) -> return i
    (VLocList xs, LSlice _ [i]) -> return $ xs!!(fromInteger i)
    _                           ->
      error $ "Could not resolve access path to a qubit identifier"

-- | Promotes a bit to an int
intOfBit :: Bool -> Integer
intOfBit b = if b then 1 else 0

{-----------------------------
 Environmental utilities
 -----------------------------}

-- | Initial environment
initEnv :: SimEnv
initEnv = SimEnv Map.empty [] [Map.empty] (ket []) Map.empty

-- | Opens a new local scope
openScope :: Simulator ()
openScope = modify $ \env -> env { active = Map.empty : active env }

-- | Closes the current local scope
closeScope :: Simulator ()
closeScope = modify $ \env -> env { active = tail $ active env }

-- | Opens a new procedure scope
openProcScope :: Simulator ()
openProcScope = modify $ \env -> env { active = [Map.empty],
                                       inactive = active env : inactive env }

-- | Restores the local scope after a procedure
closeProcScope :: Simulator ()
closeProcScope = modify $ \env -> env { active   = head (inactive env),
                                        inactive = tail (inactive env) }

-- | Finds a binding in the environment
searchBinding :: ID -> Simulator Value
searchBinding id = do
  res <- gets $ \env -> msum . map (Map.lookup id) $ (active env ++ [globals env])
  case res of
    Nothing -> error $ "Fatal: no binding found for " ++ show id
    Just v  -> return v

-- | Determines whether the current scope is global
isTopLevel :: SimEnv -> Bool
isTopLevel env = null (inactive env) && (length (active env) == 1)

-- | Adds a binding to the environment
declare :: Bool -> ID -> Value -> Simulator ()
declare isGlobal id val = do
  env <- get
  let (b:bs) = active env
  case isGlobal && isTopLevel env of
    True  -> put $ env { globals = Map.insert id val (globals env) }
    False -> put $ env { active = (Map.insert id val b) : bs }

-- | Binds parameters of a function
declareParams :: [(ID, Type)] -> [Value] -> Simulator ()
declareParams params args = mapM_ go $ zip params args where
  go ((id,_), val) = declare False id val
    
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
    Just _  -> Map.insert id val x : xs
    Nothing -> x : go xs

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
   ("gphase", \[o] -> gPhase (evalAngle o) <> gPhase (evalAngle o)),
   ("rz", \[o] -> qasmrz (evalAngle o)),
   ("rx", \[o] -> hgate .> qasmrz (evalAngle o) .> hgate),
   ("ry", \[o] -> sdggate .> hgate .> qasmrz (evalAngle o) .> hgate .> sgate),
   ("crz", \[o] -> controlled $ qasmrz (evalAngle o)),
   ("u3", \_ -> error "u3 gate not supported"),
   ("u2", \_ -> error "u2 gate not supported"),
   ("u1", \_ -> error "u1 gate not supported"),
   ("cu1", \_ -> error "cu1 gate not supported"),
   ("cu3", \_ -> error "cu3 gate not supported")]
  where evalAngle o  = case o of
          VFloat d -> fromDyadic . discretize . Continuous $ d/2.0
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
  simplifyEnv
  gets $ \env -> (outVals $ qheap env)!!(prime i)
  where measure = applyPControlled measureGate p [prime i, dual i]

-- | Applies an operator to a list of prime qubits
applyBlock :: Integral a => SBool Var -> [a] -> Pathsum DMod2 -> Simulator ()
applyBlock p is ps = modify $ \env -> env { qheap = f (qheap env) } where
  f = applyPControlled ps p (concatMap (\i -> [prime i, dual i]) is)

-- | Generates a path sum for a basic gate
generateGateSummary :: ID -> [Value] -> Simulator (Pathsum DMod2)
generateGateSummary id cargs = case Map.lookup id stdlib of
  Just ps -> return $ ps cargs
  Nothing -> do
    binding <- searchBinding id
    case binding of
      VProc _ _ _ (Just ps)         -> return ps
      VProc params ret body Nothing -> error "Unimplemented" -- do
        -- Generate a summary of the gate
        -- env <- get
        -- put $ env { pathsum = mempty, qwidth = 0, locals = [Map.empty] }
        -- bindParams (zip params (repeat (TAngle Nothing))) cargs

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

  EBOp t a bop b -> do
    v1 <- evalExpr p a
    v2 <- evalExpr p b
    result <- evalBop v1 bop v2
    if isQuantum (ty t) then return result else castValue (ty t) result

  ECall _ id args -> do
    binding <- searchBinding id
    args'   <- mapM (evalExpr p) args
    case binding of
      VProc _ Nothing _ (Just summary) -> error "unimplemented"
      VProc params _ body Nothing      -> do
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

  _  -> error "Bad operands to binary operator"
  
-- | Simulates a declaration
simDecl :: Decl ElaboratedType -> Simulator ()
simDecl decl = case decl of
  DIO _ name typ -> simDecl (DVar name typ Nothing False)

  DVar vid typ maybeExpr True -> do
      _   <- evalType typ
      val <- evalExpr 1 $ fromJust maybeExpr
      declare True vid val

  DVar vid typ (Just expr) False -> do
      _   <- evalType typ
      val <- evalExpr 1 expr
      declare False vid val

  DVar vid typ Nothing False -> do
      typ <- evalType typ
      val <- initializeVar vid typ
      declare False vid val

  DDef did dparams dreturns dbody -> do
    dreturns' <- mapM evalType dreturns
    dparams'  <- traverse (\(a, x) -> (,) a <$> evalType x) dparams
    declare True did (VProc dparams' dreturns' dbody Nothing)

  DGate gid gparams gqargs gbody -> do
    let params = zip gparams (repeat $ TFloat Nothing) ++ zip gqargs (repeat TQBit)
    declare True gid (VProc params Nothing gbody Nothing)

  DExtern _ _ _ -> error "TODO"

  DAlias  _ _   -> error "TODO"

-- | Simulate a statement
simStmt :: SBool Var -> Stmt ElaboratedType -> Simulator (Maybe Value)
simStmt p stmt = case stmt of
  SSkip _                    -> return Nothing
  SInclude _ _               -> return Nothing
  SBarrier _ _               -> return Nothing
  SPragma _ _                -> return Nothing

  SBlock _ stmts             -> do
    openScope
    foldM (\m s -> (liftM $ mplus m) $ simStmt p s) Nothing stmts
    closeScope
    return Nothing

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
        let iter ret val = (liftM $ mplus ret) (declare False id val >> simStmt p stmt)
        openScope
        foldM iter Nothing list
        closeScope
        return Nothing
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
    binding <- searchBinding root
    expr'   <- evalExpr p expr
    assignL p binding ap' expr'
    return Nothing
    
  SGateCall _ mods gid cs qs -> do
    cs'  <- mapM (evalExpr p) cs
    qs'  <- mapM (evalAP p >=> resolveLoc) qs
    mod' <- evalModifiers mods
    gate <- generateGateSummary gid cs'
    applyBlock p qs' (toDualRail $ mod' gate)
    return Nothing
      
  SAnnotated _ annots stmt   -> simStmt p stmt

  SReturn _ (Just e)         -> liftM Just $ evalExpr p e
  SReturn _ Nothing          -> return $ Just VUnit
  SExpr _ expr               -> evalExpr p expr >> return Nothing

-- | Simulates a program
simProg :: Prog ElaboratedType -> Simulator (Maybe Value)
simProg (Prog _ stmts) =
  foldM (\m s -> (liftM $ mplus m) $ simStmt 1 s) Nothing stmts

{-----------------------------
 Testing
 -----------------------------}

-- | Convenience definition for testing
simulate :: Prog ElaboratedType -> IO ()
simulate prog = do
  let (_,env) = runState (simProg prog) initEnv
  printEnv env
