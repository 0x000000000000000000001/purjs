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
import Purjs.TastPass.CountedEndoFusion.Emit (CountExpr, makeGuard, maxSafeInput, unary)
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
  , origProd :: Ident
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
    case matchSite ctx producers available expr of
      Just m | A.length st.sites < Budget.workerLimit -> do
        let
          idx = st.nextSite
          wName = privateName wPrefix (Ident (show idx))
          gName = privateName gPrefix (Ident (show idx))
          site =
            { workerName: wName
            , guardName: gName
            , origProd: m.prodName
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

matchSite
  :: Context
  -> Map Ident CountExpr
  -> Locals
  -> NeutralExpr
  -> Maybe
       { prodName :: Ident
       , countExpr :: CountExpr
       , maxN :: Int
       , count :: NeutralExpr
       , seed :: NeutralExpr
       , stepBody :: NeutralExpr
       }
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
      pure { prodName, countExpr, maxN, count, seed, stepBody }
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
                    (Qualified (Just mod.name) s.origProd)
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
