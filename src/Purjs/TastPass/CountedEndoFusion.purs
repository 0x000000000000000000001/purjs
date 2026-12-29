-- | Fuse closed iterated endofunction composition chains (e.g. Church-style
-- | builders and additive/multiplicative compositions applied to pure scalar
-- | `Int -> Int` callbacks) into guarded counted TCO loops. Falls back to the
-- | original closure chain on negative depths or count overflow.
module Purjs.TastPass.CountedEndoFusion
  ( optimize
  , module Emit
  ) where

import Prelude

import Control.Monad.State (State, get, modify_, runState)
import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Purjs.Budget as Budget
import Purjs.TastPass.Common.Names (freshPrefixFor)
import Purjs.TastPass.Common.NeutralExpr
  ( Binder
  , bounded
  , hasType
  , int
  , local
  , peel
  , require
  , scalarInput
  , typed
  )
import Purjs.TastPass.Common.ScalarWorker (makeWorkerWithBody)
import Purjs.TastPass.Common.Scope (descendLocals)
import Purjs.TastPass.CountedEndoFusion.Discover
  ( Context
  , callArgs
  , discoverProducers
  , level
  , oneAbs
  , sameModuleVar
  )
import Purjs.TastPass.CountedEndoFusion.Emit (CountExpr(..), maxSafeInput) as Emit
import Purjs.TastPass.CountedEndoFusion.Emit
  ( CountExpr(..)
  , GuardFallback(..)
  , makeGuard
  , maxSafeInput
  , mkMul
  , unary
  )
import Purjs.TastPass.Protocol (Result, privateName, smallModule, unchanged)
import PureScript.Backend.Optimizer.Convert (BackendBindingGroup, BackendModule)
import PureScript.Backend.Optimizer.CoreFn (ExprType(..), Ident(..), Literal(..), Qualified(..))
import PureScript.Backend.Optimizer.Semantics (NeutralExpr(..))
import PureScript.Backend.Optimizer.Syntax
  ( BackendOperator(..)
  , BackendOperator2(..)
  , BackendOperatorNum(..)
  , BackendSyntax(..)
  , Level(..)
  )

type Locals = Set Binder

pureEndoBody :: NeutralExpr -> Maybe NeutralExpr
pureEndoBody expr = do
  require (bounded Budget.endoMaxArity expr && hasType unary expr)
  fn <- oneAbs expr
  require (hasType Int fn.body)
  rewrite (level fn.binder) fn.body
  where
  valueRef = typed Int (NeutralExpr (Local (Just (Ident "value")) (Level 1)))
  rewrite paramLvl e = case peel e of
    Local _ l | l == paramLvl -> Just valueRef
    Lit (LitInt k) -> Just (int k)
    PrimOp (Op2 (OpIntNum op) a b)
      | op == OpAdd || op == OpSubtract || op == OpMultiply -> do
          a' <- rewrite paramLvl a
          b' <- rewrite paramLvl b
          pure (typed Int (NeutralExpr (PrimOp (Op2 (OpIntNum op) a' b'))))
    _ -> Nothing

type Site =
  { workerName :: Ident
  , guardName :: Ident
  , fallback :: GuardFallback
  , countExpr :: CountExpr
  , maxN :: Int
  , stepBody :: NeutralExpr
  }

type ScanState = { fuel :: Int, nextSite :: Int, sites :: Array Site }

scan
  :: Context
  -> String
  -> String
  -> Map Ident CountExpr
  -> Locals
  -> NeutralExpr
  -> State ScanState NeutralExpr
scan ctx wPrefix gPrefix producers available expr@(NeutralExpr syntax) = do
  st <- get
  if st.fuel <= 0 then pure expr
  else do
    modify_ (\s -> s { fuel = s.fuel - 1 })
    case matchAnySite ctx producers available expr of
      Just m | A.length st.sites < Budget.workerLimit -> do
        let
          idx = st.nextSite
          wName = privateName wPrefix (Ident (show idx))
          gName = privateName gPrefix (Ident (show idx))
          site =
            { workerName: wName
            , guardName: gName
            , fallback: m.fallback
            , countExpr: m.countExpr
            , maxN: m.maxN
            , stepBody: m.stepBody
            }
        modify_ (\s -> s { nextSite = idx + 1, sites = A.snoc s.sites site })
        pure
          ( typed Int
              ( NeutralExpr
                  ( App (NeutralExpr (Var (Qualified (Just ctx.name) gName)))
                      (NEA.cons' m.count [ m.seed ])
                  )
              )
          )
      _ -> descendLocals (scan ctx wPrefix gPrefix producers) available syntax

type MatchedSite =
  { fallback :: GuardFallback
  , countExpr :: CountExpr
  , maxN :: Int
  , count :: NeutralExpr
  , seed :: NeutralExpr
  , stepBody :: NeutralExpr
  }

matchAnySite
  :: Context -> Map Ident CountExpr -> Locals -> NeutralExpr -> Maybe MatchedSite
matchAnySite ctx producers available expr =
  case matchSite ctx producers available expr of
    Just m -> Just m
    Nothing -> matchInlinedComposeSite ctx producers available expr

matchSite
  :: Context
  -> Map Ident CountExpr
  -> Locals
  -> NeutralExpr
  -> Maybe MatchedSite
matchSite ctx producers available expr = do
  require (hasType Int expr)
  c <- callArgs expr
  prodName <- sameModuleVar ctx c.fn
  countExpr <- Map.lookup prodName producers
  let maxN = maxSafeInput countExpr
  require (maxN >= 0)
  case c.args of
    [ count, cbExpr, seed ] -> do
      require (scalarInput available count && scalarInput available seed)
      stepBody <- pureEndoBody cbExpr
      pure
        { fallback: FallbackProd (Qualified (Just ctx.name) prodName)
        , countExpr
        , maxN
        , count
        , seed
        , stepBody
        }
    _ -> Nothing

-- | Recognize inlined single-use self/binary endofunction compositions such as
-- | `let c = fromInt n in c (c f) seed` (or where PBO expanded the outer `c`
-- | into `fromInt n (c f) seed`).
matchInlinedComposeSite
  :: Context -> Map Ident CountExpr -> Locals -> NeutralExpr -> Maybe MatchedSite
matchInlinedComposeSite ctx producers available expr = do
  require (hasType Int expr)
  case peel expr of
    Let _ lLvl lRhs rest -> do
      l <- matchProdApp1 ctx producers available lRhs
      case peel rest of
        Let _ rLvl rRhs inner -> do
          r <- matchProdApp1 ctx producers available rRhs
          require (sameScalar l.count r.count)
          let p1 = Qualified (Just ctx.name) l.prodName
          let p2 = Qualified (Just ctx.name) r.prodName
          matchComposeBody ctx available lLvl rLvl l r (FallbackBinMul p1 p2) (FallbackBinAdd p1 p2)
            inner
        _ -> do
          let p = Qualified (Just ctx.name) l.prodName
          matchComposeBody ctx available lLvl lLvl l l (FallbackSelfMul p) (FallbackSelfAdd p) rest
    _ -> Nothing

type ProdApp1 = { prodName :: Ident, count :: NeutralExpr, countExpr :: CountExpr }

matchProdApp1
  :: Context -> Map Ident CountExpr -> Locals -> NeutralExpr -> Maybe ProdApp1
matchProdApp1 ctx producers available expr = do
  c <- callArgs expr
  prodName <- sameModuleVar ctx c.fn
  countExpr <- Map.lookup prodName producers
  case c.args of
    [ count ] -> require (scalarInput available count) *> pure { prodName, count, countExpr }
    _ -> Nothing

matchComposeBody
  :: Context
  -> Locals
  -> Level
  -> Level
  -> ProdApp1
  -> ProdApp1
  -> GuardFallback
  -> GuardFallback
  -> NeutralExpr
  -> Maybe MatchedSite
matchComposeBody ctx available lLvl rLvl l r mulFb addFb body = do
  outer <- matchChainApply2 ctx lLvl l.prodName l.count body
  case matchChainApply1 ctx rLvl r.prodName r.count outer.arg0 of
    Just cbExpr -> do
      require (scalarInput available outer.arg1)
      stepBody <- pureEndoBody cbExpr
      let countExpr = mkMul l.countExpr r.countExpr
      let maxN = maxSafeInput countExpr
      require (maxN >= 0)
      pure { fallback: mulFb, countExpr, maxN, count: l.count, seed: outer.arg1, stepBody }
    Nothing -> do
      inner <- matchChainApply2 ctx rLvl r.prodName r.count outer.arg1
      require (scalarInput available inner.arg1)
      stepBody <- pureEndoBody outer.arg0
      stepBody2 <- pureEndoBody inner.arg0
      require (sameStepBody stepBody stepBody2)
      let countExpr = CAdd l.countExpr r.countExpr
      let maxN = maxSafeInput countExpr
      require (maxN >= 0)
      pure { fallback: addFb, countExpr, maxN, count: l.count, seed: inner.arg1, stepBody }

sameScalar :: NeutralExpr -> NeutralExpr -> Boolean
sameScalar a b = case peel a, peel b of
  Local _ l1, Local _ l2 -> l1 == l2
  Lit (LitInt x), Lit (LitInt y) -> x == y
  _, _ -> false

sameStepBody :: NeutralExpr -> NeutralExpr -> Boolean
sameStepBody a b = case peel a, peel b of
  Local _ l1, Local _ l2 -> l1 == l2
  Lit (LitInt x), Lit (LitInt y) -> x == y
  PrimOp (Op2 (OpIntNum o1) x1 y1), PrimOp (Op2 (OpIntNum o2) x2 y2) ->
    o1 == o2 && sameStepBody x1 x2 && sameStepBody y1 y2
  _, _ -> false

matchChainApply2
  :: Context
  -> Level
  -> Ident
  -> NeutralExpr
  -> NeutralExpr
  -> Maybe { arg0 :: NeutralExpr, arg1 :: NeutralExpr }
matchChainApply2 ctx cLvl prodName count expr = do
  c <- callArgs expr
  case c.args of
    [ a0, a1 ] | local cLvl c.fn -> Just { arg0: a0, arg1: a1 }
    [ n', a0, a1 ]
      | sameModuleVar ctx c.fn == Just prodName && sameScalar n' count ->
          Just { arg0: a0, arg1: a1 }
    _ -> Nothing

matchChainApply1 :: Context -> Level -> Ident -> NeutralExpr -> NeutralExpr -> Maybe NeutralExpr
matchChainApply1 ctx cLvl prodName count expr = do
  c <- callArgs expr
  case c.args of
    [ a0 ] | local cLvl c.fn -> Just a0
    [ n', a0 ] | sameModuleVar ctx c.fn == Just prodName && sameScalar n' count -> Just a0
    _ -> Nothing

optimize :: BackendModule -> Result
optimize mod
  | not (smallModule mod) = unchanged mod
  | otherwise =
      let
        ctx = { name: mod.name, originals: Map.fromFoldable (A.concatMap _.bindings mod.bindings) }
        producers = discoverProducers ctx mod
      in
        if Map.isEmpty producers then unchanged mod
        else emitModule mod ctx producers

emitModule :: BackendModule -> Context -> Map Ident CountExpr -> Result
emitModule mod ctx producers =
  let
    wPrefix = freshPrefixFor "__purjs_endo_w_" mod
    gPrefix = freshPrefixFor "__purjs_endo_g_" mod
    mkSiteGroups s =
      [ { recursive: true
        , bindings:
            [ Tuple s.workerName
                (makeWorkerWithBody (Qualified (Just mod.name) s.workerName) s.stepBody)
            ]
        }
      , { recursive: false
        , bindings:
            [ Tuple s.guardName
                ( makeGuard
                    s.fallback
                    (Qualified (Just mod.name) s.workerName)
                    s.countExpr
                    s.maxN
                    s.stepBody
                )
            ]
        }
      ]

    stepGroup
      :: BackendBindingGroup Ident NeutralExpr
      -> State ScanState (Array (BackendBindingGroup Ident NeutralExpr))
    stepGroup group = do
      before <- get
      newBindings <- traverse
        ( \(Tuple name expr) ->
            if bounded Budget.scanNodes expr then
              Tuple name <$> scan ctx wPrefix gPrefix producers Set.empty expr
            else
              pure (Tuple name expr)
        )
        group.bindings
      after <- get
      let newSites = A.drop (A.length before.sites) after.sites
      pure (A.concatMap mkSiteGroups newSites <> [ group { bindings = newBindings } ])
    Tuple groupChunks final = runState
      (traverse stepGroup mod.bindings)
      { fuel: Budget.stateFuel, nextSite: 0, sites: [] }
    wNames = Set.fromFoldable (map _.workerName final.sites)
    gNames = Set.fromFoldable (map _.guardName final.sites)
  in
    if A.null final.sites then unchanged mod
    else
      { module_: mod { bindings = A.concat groupChunks }
      , privateNames: Set.union wNames gNames
      }
