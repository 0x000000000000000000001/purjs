-- | Pure expression and usage predicates for `Purjs.TastPass.Simplify`.
module Purjs.TastPass.Simplify.Predicates
  ( allUsesAreCalls
  , bodyInspects
  , capturesAny
  , isAtomicSub
  , isCheapAtom
  , isCoreUnaryCtor
  , isPurePartialApp
  , onlyProjectedOrTagChecked
  ) where

import Prelude

import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.TastPass.Common.NeutralExpr (appSpineHead, collectFlatApps, local, peel)
import Purjs.TastPass.Common.Scope (allNonShadowedTracking, bindsLevel, hasFreeLevel)
import PureScript.Backend.Optimizer.CoreFn (Ident(..), Literal(..), ModuleName(..), Qualified(..))
import PureScript.Backend.Optimizer.Semantics (NeutralExpr(..))
import PureScript.Backend.Optimizer.Syntax
  ( BackendAccessor(..)
  , BackendOperator(..)
  , BackendOperator1(..)
  , BackendSyntax(..)
  , Level
  , Pair(..)
  )

isCoreUnaryCtor :: Qualified Ident -> Boolean
isCoreUnaryCtor = case _ of
  Qualified (Just (ModuleName "Data.Either")) (Ident "Right") -> true
  Qualified (Just (ModuleName "Data.Either")) (Ident "Left") -> true
  Qualified (Just (ModuleName "Data.Maybe")) (Ident "Just") -> true
  _ -> false

isPurePartialApp
  :: (NeutralExpr -> Boolean) -> Map (Qualified Ident) Int -> NeutralExpr -> Boolean
isPurePartialApp isPure pureArities expr = case peel expr of
  App fn args -> case peel fn of
    Var q
      | Just arity <- Map.lookup q pureArities
      , NEA.length args < arity ->
          NEA.all isPure args
    _ -> false
  _ -> false

isCheapAtom :: NeutralExpr -> Boolean
isCheapAtom e = case peel e of
  Var _ -> true
  CtorSaturated _ _ _ _ [] -> true
  Local _ _ -> true
  Lit (LitInt _) -> true
  Lit (LitNumber _) -> true
  Lit (LitBoolean _) -> true
  Lit (LitChar _) -> true
  Lit (LitString _) -> true
  _ -> false

isAtomicSub :: NeutralExpr -> NeutralExpr -> Boolean
isAtomicSub val body = case peel val of
  Var _ -> true
  CtorSaturated _ _ _ _ [] -> true
  Lit (LitInt _) -> true
  Lit (LitNumber _) -> true
  Lit (LitBoolean _) -> true
  Lit (LitChar _) -> true
  Lit (LitString _) -> true
  Local _ l2 -> not (bindsLevel l2 body)
  _ -> false

capturesAny :: Level -> Set Level -> NeutralExpr -> Boolean
capturesAny target fvs expr =
  if Set.isEmpty fvs then false
  else not (go false expr)
  where
  go shadowed (NeutralExpr syntax) = case syntax of
    Local _ l -> l /= target || not shadowed
    other -> allNonShadowedTracking target fvs shadowed go other

allUsesAreCalls :: Level -> Set Level -> NeutralExpr -> Boolean
allUsesAreCalls target fvs expr0 = go false expr0
  where
  go shadowed expr@(NeutralExpr syntax) = case syntax of
    Local _ l -> l /= target
    App _ _
      | Local _ l <- peel (appSpineHead expr)
      , l == target
      , Tuple _ callArgs <- collectFlatApps expr ->
          not shadowed && A.all (go shadowed) callArgs
    UncurriedApp fn callArgs
      | Local _ l <- peel fn
      , l == target ->
          not shadowed && A.all (go shadowed) callArgs
    other -> allNonShadowedTracking target fvs shadowed go other

onlyProjectedOrTagChecked :: Level -> Set Level -> NeutralExpr -> Boolean
onlyProjectedOrTagChecked target fvs = go false
  where
  go shadowed (NeutralExpr syntax) = case syntax of
    Local _ l -> l /= target
    Accessor e (GetProp _) | local target e -> not shadowed
    Accessor e (GetCtorField _ _ _ _ _ _) | local target e -> not shadowed
    PrimOp (Op1 (OpIsTag _) e) | local target e -> not shadowed
    other -> allNonShadowedTracking target fvs shadowed go other

bodyInspects :: Level -> NeutralExpr -> Boolean
bodyInspects lvl expr = case peel expr of
  Branch pairs _ ->
    let
      Pair cond _ = NEA.head pairs
    in
      hasFreeLevel lvl cond
  Accessor target _ -> local lvl target
  PrimOp (Op1 (OpIsTag _) target) -> local lvl target
  Let _ _ v _ -> bodyInspects lvl v
  _ -> false
