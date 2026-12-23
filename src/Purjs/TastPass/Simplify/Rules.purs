-- | Clean modular TAST rewrite helpers for `Purjs.TastPass.Simplify`:
-- | 1. Pure JS FFI projection/forwarding/empty-object unfolding (`PureFfiMap`).
-- | 2. Static record update fusion (`Update (Lit (LitRecord base)) upd`).
-- | 3. Exact-qualified identity constructor arm elimination inside `Branch`
-- |    (`OpIsTag q x => CtorSaturated q [x._0, ..., x._n]` -> `x`).
-- | 4. Detection of single-use partial `traverseArrayImpl` bindings for fusion.
module Purjs.TastPass.Simplify.Rules
  ( tryApplyPureFfi
  , mergeRecordUpdate
  , simplifyIdentityCtorArm
  , isPartialTraverseArray
  , moduleNeedsPreSimplify
  ) where

import Prelude

import Control.Monad.State (State)
import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Foldable (any)
import Data.Map as Map
import Data.Maybe (Maybe(..), isJust)
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Purjs.Foreign.PureFfi (PureFfiMap, PureFfiRule(..))
import Purjs.TastPass.Common.Freshen (freshLevel)
import Purjs.TastPass.Common.NeutralExpr (peel)
import PureScript.Backend.Optimizer.Convert (BackendModule)
import PureScript.Backend.Optimizer.CoreFn
  ( Ident(..)
  , Literal(..)
  , ModuleName(..)
  , Prop(..)
  , Qualified(..)
  )
import PureScript.Backend.Optimizer.Semantics (NeutralExpr(..))
import PureScript.Backend.Optimizer.Syntax
  ( BackendAccessor(..)
  , BackendOperator(..)
  , BackendOperator1(..)
  , BackendSyntax(..)
  , Pair(..)
  )

tryApplyPureFfi
  :: PureFfiMap
  -> (NeutralExpr -> Boolean)
  -> NeutralExpr
  -> NEA.NonEmptyArray NeutralExpr
  -> State Int (Maybe NeutralExpr)
tryApplyPureFfi pureFfi isPure fn args
  | Map.isEmpty pureFfi = pure Nothing
  | Var q <- peel fn
  , Just rule <- Map.lookup q pureFfi =
      applyPureFfiRule isPure rule (NEA.toArray args)
  | otherwise = pure Nothing

applyPureFfiRule
  :: (NeutralExpr -> Boolean) -> PureFfiRule -> Array NeutralExpr -> State Int (Maybe NeutralExpr)
applyPureFfiRule isPure rule aArr =
  let
    nArgs = A.length aArr
    applyRest base arity = case NEA.fromArray (A.drop arity aArr) of
      Nothing -> Just base
      Just rest -> Just (NeutralExpr (App base rest))
    allDroppedPure arity keptSet =
      A.all identity
        (A.mapWithIndex (\i a -> A.elem i keptSet || isPure a) (A.take arity aArr))
  in
    case rule of
      FfiProj { arity, index }
        | nArgs >= arity, allDroppedPure arity [ index ], Just target <- A.index aArr index ->
            pure (applyRest target arity)
        | nArgs < arity, allDroppedPure nArgs [ index ] ->
            etaExpandFfi aArr arity (\full -> A.index full index)
      FfiApply { arity, fnIndex, argIndices }
        | nArgs >= arity
        , allDroppedPure arity (A.cons fnIndex argIndices)
        , Just body <- buildFfiApply aArr fnIndex argIndices ->
            pure (applyRest body arity)
        | nArgs < arity, allDroppedPure nArgs (A.cons fnIndex argIndices) ->
            etaExpandFfi aArr arity (\full -> buildFfiApply full fnIndex argIndices)
      FfiApplyEmptyObj { arity, fnIndex }
        | nArgs >= arity
        , allDroppedPure arity [ fnIndex ]
        , Just body <- buildFfiEmptyObj aArr fnIndex ->
            pure (applyRest body arity)
        | nArgs < arity, allDroppedPure nArgs [ fnIndex ] ->
            etaExpandFfi aArr arity (\full -> buildFfiEmptyObj full fnIndex)
      _ -> pure Nothing

etaExpandFfi
  :: Array NeutralExpr
  -> Int
  -> (Array NeutralExpr -> Maybe NeutralExpr)
  -> State Int (Maybe NeutralExpr)
etaExpandFfi aArr arity mkBody = do
  missing <- traverse (\_ -> Tuple Nothing <$> freshLevel) (A.range (A.length aArr) (arity - 1))
  let fullArgs = aArr <> map (\(Tuple id l) -> NeutralExpr (Local id l)) missing
  case NEA.fromArray missing, mkBody fullArgs of
    Just neMissing, Just body -> pure (Just (NeutralExpr (Abs neMissing body)))
    _, _ -> pure Nothing

buildFfiApply :: Array NeutralExpr -> Int -> Array Int -> Maybe NeutralExpr
buildFfiApply arr fnIndex argIndices = do
  fnArg <- A.index arr fnIndex
  callArgs <- traverseIdx arr argIndices
  neArgs <- NEA.fromArray callArgs
  Just (NeutralExpr (App fnArg neArgs))

buildFfiEmptyObj :: Array NeutralExpr -> Int -> Maybe NeutralExpr
buildFfiEmptyObj arr fnIndex = do
  fnArg <- A.index arr fnIndex
  Just (NeutralExpr (App fnArg (NEA.singleton (NeutralExpr (Lit (LitRecord []))))))

traverseIdx :: forall a. Array a -> Array Int -> Maybe (Array a)
traverseIdx arr idxs = go 0 []
  where
  go i acc = case A.index idxs i of
    Nothing -> Just acc
    Just idx -> case A.index arr idx of
      Nothing -> Nothing
      Just v -> go (i + 1) (A.snoc acc v)

-- | Merge `Update (Lit (LitRecord baseProps)) updProps` into a single closed
-- | `Lit (LitRecord merged)` when all updated and overwritten values are pure.
mergeRecordUpdate
  :: (NeutralExpr -> Boolean)
  -> NeutralExpr
  -> Array (Prop NeutralExpr)
  -> Maybe NeutralExpr
mergeRecordUpdate isPure base updProps = case peel base of
  Lit (LitRecord baseProps)
    | A.all (\(Prop _ v) -> isPure v) updProps
    , A.all (\(Prop _ v) -> isPure v) baseProps ->
        let
          updKeys = map (\(Prop k _) -> k) updProps
          keptBase = A.filter (\(Prop k _) -> not (A.elem k updKeys)) baseProps
        in
          Just (NeutralExpr (Lit (LitRecord (keptBase <> updProps))))
  _ -> Nothing

-- | Under `OpIsTag q scrut` where `scrut` is a pure `Local`/`Var`, rewrite a
-- | branch body that reconstructs `CtorSaturated q ... [scrut._0, ..., scrut._k]`
-- | directly back to `scrut` (eliminating redundant `Left`/`Right`/`Just` clones).
simplifyIdentityCtorArm :: NeutralExpr -> NeutralExpr -> NeutralExpr
simplifyIdentityCtorArm cond body =
  case matchIdentityCtorArm cond body of
    Just scrut -> scrut
    Nothing -> body

matchIdentityCtorArm :: NeutralExpr -> NeutralExpr -> Maybe NeutralExpr
matchIdentityCtorArm cond body = case peel cond of
  PrimOp (Op1 (OpIsTag tagQ) scrut)
    | isStableScrutinee (peel scrut)
    , CtorSaturated ctorQ _ _ _ fields <- peel body
    , ctorQ == tagQ
    , allFieldsProjectFrom tagQ scrut fields ->
        Just scrut
  _ -> Nothing
  where
  isStableScrutinee = case _ of
    Local _ _ -> true
    Var _ -> true
    _ -> false

  allFieldsProjectFrom tagQ scrut fields =
    not (A.null fields) && A.all identity
      ( A.mapWithIndex
          ( \idx (Tuple _ fieldExpr) -> case peel fieldExpr of
              Accessor target (GetCtorField fieldQ _ _ _ _ fieldIdx) ->
                fieldQ == tagQ && fieldIdx == idx && sameScrutinee (peel target) (peel scrut)
              _ -> false
          )
          fields
      )

  sameScrutinee a b = case a, b of
    Local _ l1, Local _ l2 -> l1 == l2
    Var q1, Var q2 -> q1 == q2
    _, _ -> false

-- | Recognize a 4-arg partial `Data.Traversable.traverseArrayImpl(a, m, p, f)`
-- | binding so single-use `sequence` wrappers inline onto `mapWithIndexArray`.
isPartialTraverseArray :: NeutralExpr -> Boolean
isPartialTraverseArray expr = case peel expr of
  App fn args
    | Var (Qualified (Just (ModuleName "Data.Traversable")) (Ident "traverseArrayImpl")) <- peel fn
    , NEA.length args == 4 -> true
  _ -> false

-- | Fast O(AST) check to skip a pre-StaticSpec `Simplify` pass on modules that
-- | contain none of the pre-StaticSpec rewrite triggers.
moduleNeedsPreSimplify :: PureFfiMap -> BackendModule -> Boolean
moduleNeedsPreSimplify pureFfi mod =
  any (\g -> any (\(Tuple _ e) -> exprHasTrigger e) g.bindings) mod.bindings
  where
  hasFfi = not (Map.isEmpty pureFfi)

  isRecOrUpdate = case _ of
    Lit (LitRecord _) -> true
    Update _ _ -> true
    _ -> false

  isCoreUnaryCtorApp e = case peel e of
    App fn args | [ _ ] <- NEA.toArray args, Var q <- peel fn -> case q of
      Qualified (Just (ModuleName "Data.Either")) (Ident "Right") -> true
      Qualified (Just (ModuleName "Data.Either")) (Ident "Left") -> true
      Qualified (Just (ModuleName "Data.Maybe")) (Ident "Just") -> true
      _ -> false
    _ -> false

  exprHasTrigger (NeutralExpr syn) = case syn of
    Var q | hasFfi && Map.member q pureFfi -> true
    Var (Qualified (Just (ModuleName "Data.Traversable")) (Ident "traverseArrayImpl")) -> true
    Update base _ | isRecOrUpdate (peel base) -> true
    App fn _ | Fail _ <- peel fn -> true
    PrimOp (Op1 (OpIsTag _) arg) | isCoreUnaryCtorApp arg -> true
    Accessor target (GetCtorField _ _ _ _ _ 0) | isCoreUnaryCtorApp target -> true
    Branch pairs def ->
      NEA.any
        (\(Pair c b) -> isJust (matchIdentityCtorArm c b) || exprHasTrigger c || exprHasTrigger b)
        pairs
        || exprHasTrigger def
    other -> any exprHasTrigger other
