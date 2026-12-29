-- | Iteration-count polynomials, overflow bounds, and guarded TCO worker
-- | emission for `Purjs.TastPass.CountedEndoFusion`.
module Purjs.TastPass.CountedEndoFusion.Emit
  ( CountExpr(..)
  , GuardFallback(..)
  , chain
  , makeGuard
  , maxSafeInput
  , mkMul
  , unary
  ) where

import Prelude

import Data.Array.NonEmpty as NEA
import Data.Int (toNumber)
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Purjs.Budget as Budget
import Purjs.TastPass.Common.NeutralExpr (int, typed)
import PureScript.Backend.Optimizer.CoreFn (ExprType(..), Ident(..), Qualified)
import PureScript.Backend.Optimizer.Semantics (NeutralExpr(..))
import PureScript.Backend.Optimizer.Syntax
  ( BackendOperator(..)
  , BackendOperator2(..)
  , BackendOperatorNum(..)
  , BackendOperatorOrd(..)
  , BackendSyntax(..)
  , Level(..)
  , Pair(..)
  )

data CountExpr
  = CConst Int
  | CVar
  | CAdd CountExpr CountExpr
  | CMul CountExpr CountExpr
  | CSquare CountExpr

derive instance Eq CountExpr

unary :: ExprType
unary = Func [ Int ] Int

chain :: ExprType
chain = Func [ unary, Int ] Int

mkMul :: CountExpr -> CountExpr -> CountExpr
mkMul a b = if a == b then CSquare a else CMul a b

evalMaxSub :: CountExpr -> Number -> Number
evalMaxSub expr n = _.hi (go expr)
  where
  go = case _ of
    CConst k -> let v = toNumber k in { val: v, hi: v }
    CVar -> { val: n, hi: n }
    CAdd a b ->
      let
        ra = go a
        rb = go b
        v = ra.val + rb.val
      in
        { val: v, hi: max v (max ra.hi rb.hi) }
    CMul a b ->
      let
        ra = go a
        rb = go b
        v = ra.val * rb.val
      in
        { val: v, hi: max v (max ra.hi rb.hi) }
    CSquare a ->
      let
        ra = go a
        v = ra.val * ra.val
      in
        { val: v, hi: max v ra.hi }

maxSafeInput :: CountExpr -> Int
maxSafeInput expr
  | evalMaxSub expr 0.0 > Budget.int32MaxFloat = -1
  | otherwise = search 0 (top :: Int)
      where
      search lo hi
        | lo >= hi = lo
        | otherwise =
            let
              mid = lo + ((hi - lo - 1) / 2) + 1
            in
              if evalMaxSub expr (toNumber mid) <= Budget.int32MaxFloat then search mid hi
              else search lo (mid - 1)

emitCount :: Int -> NeutralExpr -> CountExpr -> Tuple Int NeutralExpr
emitCount nextLvl nExpr = go nextLvl
  where
  binary op a b = typed Int (NeutralExpr (PrimOp (Op2 (OpIntNum op) a b)))
  go lvl = case _ of
    CConst k -> Tuple lvl (int k)
    CVar -> Tuple lvl nExpr
    CAdd a b ->
      let
        Tuple l1 a' = go lvl a
        Tuple l2 b' = go l1 b
      in
        Tuple l2 (binary OpAdd a' b')
    CMul a b ->
      let
        Tuple l1 a' = go lvl a
        Tuple l2 b' = go l1 b
      in
        Tuple l2 (binary OpMultiply a' b')
    CSquare a ->
      let
        Tuple l1 a' = go lvl a
        sqRef = typed Int (NeutralExpr (Local (Just (Ident "sq")) (Level l1)))
      in
        Tuple (l1 + 1)
          ( typed Int
              ( NeutralExpr
                  (Let (Just (Ident "sq")) (Level l1) a' (binary OpMultiply sqRef sqRef))
              )
          )

data GuardFallback
  = FallbackProd (Qualified Ident)
  | FallbackSelfMul (Qualified Ident)
  | FallbackSelfAdd (Qualified Ident)
  | FallbackBinMul (Qualified Ident) (Qualified Ident)
  | FallbackBinAdd (Qualified Ident) (Qualified Ident)

makeGuard
  :: GuardFallback
  -> Qualified Ident
  -> CountExpr
  -> Int
  -> NeutralExpr
  -> NeutralExpr
makeGuard fb worker countExpr maxN stepBody =
  typed (Func [ Int, Int ] Int) $ NeutralExpr $ Abs
    ( NEA.cons' (Tuple (Just (Ident "depth")) (Level 0))
        [ Tuple (Just (Ident "seed")) (Level 1) ]
    )
    body
  where
  depth = typed Int (NeutralExpr (Local (Just (Ident "depth")) (Level 0)))
  seed = typed Int (NeutralExpr (Local (Just (Ident "seed")) (Level 1)))
  Tuple nextLvl totalCount = emitCount 2 depth countExpr
  cbLvl = Level nextLvl
  cbExpr = typed unary
    ( NeutralExpr
        ( Abs (NEA.singleton (Tuple (Just (Ident "x")) cbLvl))
            (rebindLevel (Level 1) cbLvl stepBody)
        )
    )
  inRange = typed Boolean
    ( NeutralExpr
        ( PrimOp
            ( Op2 OpBooleanAnd
                (NeutralExpr (PrimOp (Op2 (OpIntOrd OpGte) depth (int 0))))
                (NeutralExpr (PrimOp (Op2 (OpIntOrd OpLte) depth (int maxN))))
            )
        )
    )
  fastCall = typed Int
    (NeutralExpr (App (NeutralExpr (Var worker)) (NEA.cons' totalCount [ seed ])))
  fallback = buildFallback (nextLvl + 1) depth cbExpr seed fb
  body = typed Int (NeutralExpr (Branch (NEA.singleton (Pair inRange fastCall)) fallback))

buildFallback :: Int -> NeutralExpr -> NeutralExpr -> NeutralExpr -> GuardFallback -> NeutralExpr
buildFallback lvl depth cbExpr seed = case _ of
  FallbackProd origProd ->
    let
      s1 = typed chain (NeutralExpr (App (NeutralExpr (Var origProd)) (NEA.singleton depth)))
      s2 = typed unary (NeutralExpr (App s1 (NEA.singleton cbExpr)))
    in
      typed Int (NeutralExpr (App s2 (NEA.singleton seed)))
  FallbackSelfMul p ->
    let
      cLvl = Level lvl
      cRef = typed chain (NeutralExpr (Local (Just (Ident "c")) cLvl))
      cDef = typed chain (NeutralExpr (App (NeutralExpr (Var p)) (NEA.singleton depth)))
      inner = typed unary (NeutralExpr (App cRef (NEA.singleton cbExpr)))
      call = typed Int (NeutralExpr (App cRef (NEA.cons' inner [ seed ])))
    in
      typed Int (NeutralExpr (Let (Just (Ident "c")) cLvl cDef call))
  FallbackSelfAdd p ->
    let
      cLvl = Level lvl
      cRef = typed chain (NeutralExpr (Local (Just (Ident "c")) cLvl))
      cDef = typed chain (NeutralExpr (App (NeutralExpr (Var p)) (NEA.singleton depth)))
      inner = typed Int (NeutralExpr (App cRef (NEA.cons' cbExpr [ seed ])))
      call = typed Int (NeutralExpr (App cRef (NEA.cons' cbExpr [ inner ])))
    in
      typed Int (NeutralExpr (Let (Just (Ident "c")) cLvl cDef call))
  FallbackBinMul p1 p2 ->
    let
      lLvl = Level lvl
      rLvl = Level (lvl + 1)
      lRef = typed chain (NeutralExpr (Local (Just (Ident "l")) lLvl))
      rRef = typed chain (NeutralExpr (Local (Just (Ident "r")) rLvl))
      lDef = typed chain (NeutralExpr (App (NeutralExpr (Var p1)) (NEA.singleton depth)))
      rDef = typed chain (NeutralExpr (App (NeutralExpr (Var p2)) (NEA.singleton depth)))
      inner = typed unary (NeutralExpr (App rRef (NEA.singleton cbExpr)))
      call = typed Int (NeutralExpr (App lRef (NEA.cons' inner [ seed ])))
    in
      typed Int
        ( NeutralExpr
            ( Let (Just (Ident "l")) lLvl lDef
                (typed Int (NeutralExpr (Let (Just (Ident "r")) rLvl rDef call)))
            )
        )
  FallbackBinAdd p1 p2 ->
    let
      lLvl = Level lvl
      rLvl = Level (lvl + 1)
      lRef = typed chain (NeutralExpr (Local (Just (Ident "l")) lLvl))
      rRef = typed chain (NeutralExpr (Local (Just (Ident "r")) rLvl))
      lDef = typed chain (NeutralExpr (App (NeutralExpr (Var p1)) (NEA.singleton depth)))
      rDef = typed chain (NeutralExpr (App (NeutralExpr (Var p2)) (NEA.singleton depth)))
      inner = typed Int (NeutralExpr (App rRef (NEA.cons' cbExpr [ seed ])))
      call = typed Int (NeutralExpr (App lRef (NEA.cons' cbExpr [ inner ])))
    in
      typed Int
        ( NeutralExpr
            ( Let (Just (Ident "l")) lLvl lDef
                (typed Int (NeutralExpr (Let (Just (Ident "r")) rLvl rDef call)))
            )
        )

rebindLevel :: Level -> Level -> NeutralExpr -> NeutralExpr
rebindLevel old new (NeutralExpr syntax) = NeutralExpr case syntax of
  Local _ l | l == old -> Local (Just (Ident "x")) new
  other -> map (rebindLevel old new) other
