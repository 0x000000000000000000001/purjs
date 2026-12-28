-- | Monotonic binder alpha-renaming for `Purjs.TastPass` (direct uncurried
-- | state-threading without `Control.Monad.State` or `Traversable` closures).
module Purjs.TastPass.Common.Freshen
  ( freshLevel
  , freshenAbsDirect
  , freshenAbsM
  , freshenBindersDirect
  , freshenBindersM
  , freshenWithEnvDirect
  ) where

import Prelude

import Control.Monad.State (State, get, put)
import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Purjs.TastPass.Common.NeutralExpr (Binder)
import Purjs.TastPass.Common.ScopeWalk (stateArray, stateNea, stateSyntax)
import PureScript.Backend.Optimizer.Semantics (NeutralExpr(..))
import PureScript.Backend.Optimizer.Syntax (BackendSyntax(..), Level(..))

freshLevel :: State Int Level
freshLevel = do
  n <- get
  put (n + 1)
  pure (Level n)

freshenBindersArrDirect
  :: Map Binder Level
  -> Int
  -> Array Binder
  -> Tuple Int (Tuple (Map Binder Level) (Array Binder))
freshenBindersArrDirect env0 n0 bs =
  let
    Tuple (Tuple n1 env1) out = stateArray step (Tuple n0 env0) bs
  in
    Tuple n1 (Tuple env1 out)
  where
  step (Tuple n env) b@(Tuple mbId _) =
    let
      l' = Level n
    in
      Tuple (Tuple (n + 1) (Map.insert b l' env)) (Tuple mbId l')

freshenBindersNeaDirect
  :: Map Binder Level
  -> Int
  -> NEA.NonEmptyArray Binder
  -> Tuple Int (Tuple (Map Binder Level) (NEA.NonEmptyArray Binder))
freshenBindersNeaDirect env0 n0 ps =
  let
    Tuple (Tuple n1 env1) out = stateNea step (Tuple n0 env0) ps
  in
    Tuple n1 (Tuple env1 out)
  where
  step (Tuple n env) b@(Tuple mbId _) =
    let
      l' = Level n
    in
      Tuple (Tuple (n + 1) (Map.insert b l' env)) (Tuple mbId l')

freshenBindersDirect :: Int -> NeutralExpr -> Tuple Int NeutralExpr
freshenBindersDirect n0 expr = freshenWithEnvDirect Map.empty n0 expr

freshenAbsDirect
  :: Int
  -> NEA.NonEmptyArray Binder
  -> NeutralExpr
  -> Tuple Int (Tuple (NEA.NonEmptyArray Binder) NeutralExpr)
freshenAbsDirect n0 params body =
  let
    Tuple n1 (Tuple env' ps') = freshenBindersNeaDirect Map.empty n0 params
    Tuple n2 body' = freshenWithEnvDirect env' n1 body
  in
    Tuple n2 (Tuple ps' body')

freshenWithEnvDirect :: Map Binder Level -> Int -> NeutralExpr -> Tuple Int NeutralExpr
freshenWithEnvDirect env n0 expr@(NeutralExpr syntax) = case syntax of
  Local mbId l ->
    case Map.lookup (Tuple mbId l) env of
      Just l' -> Tuple n0 (NeutralExpr (Local mbId l'))
      Nothing -> Tuple n0 expr
  Let ident l v b ->
    let
      Tuple n1 v' = freshenWithEnvDirect env n0 v
      l' = Level n1
      Tuple n2 b' = freshenWithEnvDirect (Map.insert (Tuple ident l) l' env) (n1 + 1) b
    in
      Tuple n2 (NeutralExpr (Let ident l' v' b'))
  EffectBind ident l v b ->
    let
      Tuple n1 v' = freshenWithEnvDirect env n0 v
      l' = Level n1
      Tuple n2 b' = freshenWithEnvDirect (Map.insert (Tuple ident l) l' env) (n1 + 1) b
    in
      Tuple n2 (NeutralExpr (EffectBind ident l' v' b'))
  Abs params b ->
    let
      Tuple n1 (Tuple env' ps') = freshenBindersNeaDirect env n0 params
      Tuple n2 b' = freshenWithEnvDirect env' n1 b
    in
      Tuple n2 (NeutralExpr (Abs ps' b'))
  UncurriedAbs params b ->
    let
      Tuple n1 (Tuple env' ps') = freshenBindersArrDirect env n0 params
      Tuple n2 b' = freshenWithEnvDirect env' n1 b
    in
      Tuple n2 (NeutralExpr (UncurriedAbs ps' b'))
  UncurriedEffectAbs params b ->
    let
      Tuple n1 (Tuple env' ps') = freshenBindersArrDirect env n0 params
      Tuple n2 b' = freshenWithEnvDirect env' n1 b
    in
      Tuple n2 (NeutralExpr (UncurriedEffectAbs ps' b'))
  LetRec l binds b ->
    let
      l' = Level n0
      env' = A.foldl (\acc (Tuple id _) -> Map.insert (Tuple (Just id) l) l' acc) env
        (NEA.toArray binds)
      Tuple n1 binds' = stateNea
        ( \n (Tuple id v) ->
            let Tuple n' v' = freshenWithEnvDirect env' n v in Tuple n' (Tuple id v')
        )
        (n0 + 1)
        binds
      Tuple n2 b' = freshenWithEnvDirect env' n1 b
    in
      Tuple n2 (NeutralExpr (LetRec l' binds' b'))
  other ->
    let
      Tuple n1 s' = stateSyntax (freshenWithEnvDirect env) n0 other
    in
      Tuple n1 (NeutralExpr s')

freshenBindersM :: NeutralExpr -> State Int NeutralExpr
freshenBindersM expr = do
  n0 <- get
  let Tuple n1 res = freshenBindersDirect n0 expr
  put n1
  pure res

freshenAbsM
  :: NEA.NonEmptyArray Binder
  -> NeutralExpr
  -> State Int (Tuple (NEA.NonEmptyArray Binder) NeutralExpr)
freshenAbsM params body = do
  n0 <- get
  let Tuple n1 res = freshenAbsDirect n0 params body
  put n1
  pure res
