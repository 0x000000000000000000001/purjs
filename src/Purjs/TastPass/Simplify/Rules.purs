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
import Data.Maybe (Maybe(..))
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
      let
        aArr = NEA.toArray args
        nArgs = A.length aArr
        applyRest base arity = case NEA.fromArray (A.drop arity aArr) of
          Nothing -> Just base
          Just rest -> Just (NeutralExpr (App base rest))
        allDroppedPure arity keptSet =
          A.all identity
            ( A.mapWithIndex
                (\i a -> A.elem i keptSet || isPure a)
                (A.take arity aArr)
            )
        etaExpand arity mkBody = do
          missing <- traverse (\_ -> Tuple Nothing <$> freshLevel) (A.range nArgs (arity - 1))
          let
            fullArgs = aArr <> map (\(Tuple id l) -> NeutralExpr (Local id l)) missing
          case NEA.fromArray missing, mkBody fullArgs of
            Just neMissing, Just body -> pure (Just (NeutralExpr (Abs neMissing body)))
            _, _ -> pure Nothing
      in
        case rule of
          FfiProj { arity, index }
            | nArgs >= arity
            , allDroppedPure arity [ index ]
            , Just target <- A.index aArr index ->
                pure (applyRest target arity)
            | nArgs < arity
            , allDroppedPure nArgs [ index ] ->
                etaExpand arity (\full -> A.index full index)
          FfiApply { arity, fnIndex, argIndices }
            | nArgs >= arity
            , allDroppedPure arity (A.cons fnIndex argIndices)
            , Just fnArg <- A.index aArr fnIndex
            , Just callArgs <- traverseIdx aArr argIndices
            , Just neArgs <- NEA.fromArray callArgs ->
                pure (applyRest (NeutralExpr (App fnArg neArgs)) arity)
            | nArgs < arity
            , allDroppedPure nArgs (A.cons fnIndex argIndices) ->
                etaExpand arity
                  ( \full -> do
                      fnArg <- A.index full fnIndex
                      callArgs <- traverseIdx full argIndices
                      neArgs <- NEA.fromArray callArgs
                      Just (NeutralExpr (App fnArg neArgs))
                  )
          FfiApplyEmptyObj { arity, fnIndex }
            | nArgs >= arity
            , allDroppedPure arity [ fnIndex ]
            , Just fnArg <- A.index aArr fnIndex ->
                pure
                  ( applyRest
                      (NeutralExpr (App fnArg (NEA.singleton (NeutralExpr (Lit (LitRecord []))))))
                      arity
                  )
            | nArgs < arity
            , allDroppedPure nArgs [ fnIndex ] ->
                etaExpand arity
                  ( \full -> do
                      fnArg <- A.index full fnIndex
                      Just
                        (NeutralExpr (App fnArg (NEA.singleton (NeutralExpr (Lit (LitRecord []))))))
                  )
          _ -> pure Nothing
  | otherwise = pure Nothing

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
simplifyIdentityCtorArm cond body = case peel cond of
  PrimOp (Op1 (OpIsTag tagQ) scrut)
    | isStableScrutinee (peel scrut)
    , CtorSaturated ctorQ _ _ _ fields <- peel body
    , ctorQ == tagQ
    , allFieldsProjectFrom tagQ scrut fields ->
        scrut
  _ -> body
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
-- | contain neither pure-FFI references, record updates, nor `traverseArrayImpl`.
moduleNeedsPreSimplify :: PureFfiMap -> BackendModule -> Boolean
moduleNeedsPreSimplify pureFfi mod =
  any (\g -> any (\(Tuple _ e) -> exprHasTrigger e) g.bindings) mod.bindings
  where
  hasFfi = not (Map.isEmpty pureFfi)

  exprHasTrigger (NeutralExpr syn) = case syn of
    Var q | hasFfi && Map.member q pureFfi -> true
    Var (Qualified (Just (ModuleName "Data.Traversable")) (Ident "traverseArrayImpl")) -> true
    Update _ _ -> true
    PrimOp (Op1 (OpIsTag _) _) -> true
    other -> any exprHasTrigger other
