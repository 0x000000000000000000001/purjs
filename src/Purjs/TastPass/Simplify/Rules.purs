-- | Clean modular TAST rewrite helpers for `Purjs.TastPass.Simplify`:
-- | 1. Pure JS FFI projection/forwarding/empty-object unfolding (`PureFfiMap`).
-- | 2. Static record update fusion (`Update (Lit (LitRecord base)) upd`).
-- | 3. Exact-qualified identity constructor arm elimination inside `Branch`
-- |    (`OpIsTag q x => CtorSaturated q [x._0, ..., x._n]` -> `x`).
-- | 4. Detection of single-use partial `traverseArrayImpl` bindings for fusion.
module Purjs.TastPass.Simplify.Rules
  ( tryApplyPureFfiDirect
  , mergeRecordUpdate
  , matchIdentityCtorArm
  , simplifyIdentityCtorArm
  , matchNullaryTag
  , caseOfCaseFits
  , isPartialTraverseArray
  , moduleNeedsPreSimplify
  ) where

import Prelude

import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Foldable (any)
import Data.Map as Map
import Data.Maybe (Maybe(..), isJust)
import Data.Tuple (Tuple(..))
import Purjs.Budget as Budget
import Purjs.Foreign.PureFfi (PureFfiMap, PureFfiRule(..))
import Purjs.TastPass.Common.NeutralExpr (peel)
import Purjs.TastPass.Common.Scope (exprSizeCap)
import Purjs.TastPass.Common.ScopeWalk (syntaxAny)
import Purjs.TastPass.Simplify.EtaLift (canEtaLift)
import Purjs.TastPass.Simplify.Sink (hasSinkCandidate)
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
  , BackendOperator2(..)
  , BackendOperatorNum(..)
  , BackendOperatorOrd(..)
  , BackendSyntax(..)
  , Level
  , Pair(..)
  )

tryApplyPureFfiDirect
  :: PureFfiMap
  -> (NeutralExpr -> Boolean)
  -> (Int -> Tuple Int Level)
  -> Int
  -> NeutralExpr
  -> NEA.NonEmptyArray NeutralExpr
  -> Maybe (Tuple Int NeutralExpr)
tryApplyPureFfiDirect pureFfi isPure allocLvl n0 fn args = case tryInlinePurePrim isPure fn args of
  Just rewritten -> Just (Tuple n0 rewritten)
  Nothing -> case tryInlinePrimOrdDirect isPure allocLvl n0 fn args of
    Just r -> Just r
    Nothing
      | Map.isEmpty pureFfi -> Nothing
      | Var q <- peel fn
      , Just rule <- Map.lookup q pureFfi ->
          applyPureFfiRuleDirect isPure allocLvl n0 rule (NEA.toArray args)
      | otherwise -> Nothing

tryInlinePrimOrdDirect
  :: (NeutralExpr -> Boolean)
  -> (Int -> Tuple Int Level)
  -> Int
  -> NeutralExpr
  -> NEA.NonEmptyArray NeutralExpr
  -> Maybe (Tuple Int NeutralExpr)
tryInlinePrimOrdDirect isPure allocLvl n0 fn args = case peel fn, NEA.toArray args of
  Var (Qualified (Just (ModuleName "Data.Ord")) (Ident fnName)), aArr
    | Just mkOrd <- primOrdOp fnName
    , Just lt <- A.index aArr 0
    , Just eq_ <- A.index aArr 1
    , Just gt <- A.index aArr 2
    , Just x <- A.index aArr 3
    , Just y <- A.index aArr 4
    , isPure lt && isPure eq_ && isPure gt ->
        let
          Tuple n1 (Tuple wrapX xRef) = bindIfNonAtom n0 x
          Tuple n2 (Tuple wrapY yRef) = bindIfNonAtom n1 y
          branch = NeutralExpr
            ( Branch
                ( NEA.cons' (Pair (NeutralExpr (PrimOp (Op2 (mkOrd OpLt) xRef yRef))) lt)
                    [ Pair (NeutralExpr (PrimOp (Op2 (mkOrd OpEq) xRef yRef))) eq_ ]
                )
                gt
            )
          res = wrapX (wrapY branch)
          out = case NEA.fromArray (A.drop 5 aArr) of
            Nothing -> res
            Just rest -> NeutralExpr (App res rest)
        in
          Just (Tuple n2 out)
  _, _ -> Nothing
  where
  primOrdOp = case _ of
    "ordIntImpl" -> Just OpIntOrd
    "ordNumberImpl" -> Just OpNumberOrd
    "ordStringImpl" -> Just OpStringOrd
    "ordCharImpl" -> Just OpCharOrd
    "ordBooleanImpl" -> Just OpBooleanOrd
    _ -> Nothing

  bindIfNonAtom n e = case peel e of
    Local _ _ -> Tuple n (Tuple identity e)
    Var _ -> Tuple n (Tuple identity e)
    Lit _ -> Tuple n (Tuple identity e)
    _ ->
      let
        Tuple n' l = allocLvl n
      in
        Tuple n'
          (Tuple (\body -> NeutralExpr (Let Nothing l e body)) (NeutralExpr (Local Nothing l)))

tryInlinePurePrim
  :: (NeutralExpr -> Boolean) -> NeutralExpr -> NEA.NonEmptyArray NeutralExpr -> Maybe NeutralExpr
tryInlinePurePrim isPure fn args = case peel fn, NEA.toArray args of
  Var (Qualified (Just (ModuleName mn)) (Ident fnName)), aArr
    | Just a <- A.index aArr 0
    , Just b <- A.index aArr 1 ->
        let
          applyRest res = case NEA.fromArray (A.drop 2 aArr) of
            Nothing -> Just res
            Just rest -> Just (NeutralExpr (App res rest))
        in
          case mn, fnName of
            "Data.Function", "const" | isPure b -> applyRest a
            "Data.Semiring", "intAdd" -> applyRest (NeutralExpr (PrimOp (Op2 (OpIntNum OpAdd) a b)))
            "Data.Semiring", "intMul" ->
              applyRest (NeutralExpr (PrimOp (Op2 (OpIntNum OpMultiply) a b)))
            "Data.Semiring", "numAdd" ->
              applyRest (NeutralExpr (PrimOp (Op2 (OpNumberNum OpAdd) a b)))
            "Data.Semiring", "numMul" ->
              applyRest (NeutralExpr (PrimOp (Op2 (OpNumberNum OpMultiply) a b)))
            "Data.Ring", "intSub" ->
              applyRest (NeutralExpr (PrimOp (Op2 (OpIntNum OpSubtract) a b)))
            "Data.Ring", "numSub" ->
              applyRest (NeutralExpr (PrimOp (Op2 (OpNumberNum OpSubtract) a b)))
            "Data.Semigroup", "concatString" ->
              applyRest (NeutralExpr (PrimOp (Op2 OpStringAppend a b)))
            "Record.Unsafe", "unsafeGet"
              | Lit (LitString k) <- peel a ->
                  applyRest (NeutralExpr (Accessor b (GetProp k)))
            _, _ -> Nothing
  _, _ -> Nothing

applyPureFfiRuleDirect
  :: (NeutralExpr -> Boolean)
  -> (Int -> Tuple Int Level)
  -> Int
  -> PureFfiRule
  -> Array NeutralExpr
  -> Maybe (Tuple Int NeutralExpr)
applyPureFfiRuleDirect isPure allocLvl n0 rule aArr =
  let
    nArgs = A.length aArr
    applyRest base arity = case NEA.fromArray (A.drop arity aArr) of
      Nothing -> Just (Tuple n0 base)
      Just rest -> Just (Tuple n0 (NeutralExpr (App base rest)))
    allDroppedPure arity keptSet =
      A.all identity
        (A.mapWithIndex (\i a -> A.elem i keptSet || isPure a) (A.take arity aArr))
  in
    case rule of
      FfiProj { arity, index }
        | nArgs >= arity, allDroppedPure arity [ index ], Just target <- A.index aArr index ->
            applyRest target arity
        | nArgs < arity, allDroppedPure nArgs [ index ] ->
            etaExpandFfiDirect allocLvl n0 aArr arity (\full -> A.index full index)
      FfiApply { arity, fnIndex, argIndices }
        | nArgs >= arity
        , allDroppedPure arity (A.cons fnIndex argIndices)
        , Just body <- buildFfiApply aArr fnIndex argIndices ->
            applyRest body arity
        | nArgs < arity, allDroppedPure nArgs (A.cons fnIndex argIndices) ->
            etaExpandFfiDirect allocLvl n0 aArr arity
              (\full -> buildFfiApply full fnIndex argIndices)
      FfiApplyEmptyObj { arity, fnIndex }
        | nArgs >= arity
        , allDroppedPure arity [ fnIndex ]
        , Just body <- buildFfiEmptyObj aArr fnIndex ->
            applyRest body arity
        | nArgs < arity, allDroppedPure nArgs [ fnIndex ] ->
            etaExpandFfiDirect allocLvl n0 aArr arity (\full -> buildFfiEmptyObj full fnIndex)
      _ -> Nothing

etaExpandFfiDirect
  :: (Int -> Tuple Int Level)
  -> Int
  -> Array NeutralExpr
  -> Int
  -> (Array NeutralExpr -> Maybe NeutralExpr)
  -> Maybe (Tuple Int NeutralExpr)
etaExpandFfiDirect allocLvl n0 aArr arity mkBody =
  let
    need = arity - A.length aArr
    go i n acc
      | i >= need = Tuple n acc
      | otherwise =
          let
            Tuple n' l = allocLvl n
          in
            go (i + 1) n' (A.snoc acc (Tuple Nothing l))
    Tuple n1 missing = go 0 n0 []
    fullArgs = aArr <> map (\(Tuple id l) -> NeutralExpr (Local id l)) missing
  in
    case NEA.fromArray missing, mkBody fullArgs of
      Just neMissing, Just body -> Just (Tuple n1 (NeutralExpr (Abs neMissing body)))
      _, _ -> Nothing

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

-- | Exact tag comparison for nullary constructor `Var`s.
matchNullaryTag :: Qualified Ident -> Qualified Ident -> Maybe Boolean
matchNullaryTag q tag
  | q == tag = Just true
  | isKnownNullaryCtor q = Just false
  | otherwise = Nothing

isKnownNullaryCtor :: Qualified Ident -> Boolean
isKnownNullaryCtor (Qualified (Just (ModuleName mn)) (Ident fn)) = case mn, fn of
  "Data.Ordering", "LT" -> true
  "Data.Ordering", "EQ" -> true
  "Data.Ordering", "GT" -> true
  "Data.Maybe", "Nothing" -> true
  "Data.List.Types", "Nil" -> true
  "Data.Map.Internal", "Leaf" -> true
  _, _ -> false
isKnownNullaryCtor _ = false

-- | Size check for case-of-case commuting: when every branch arm returns a
-- | known constructor tag, commuting selects a single outer arm per case with
-- | zero net code duplication, so a wider size cap is safe.
caseOfCaseFits :: NEA.NonEmptyArray (Pair NeutralExpr) -> NeutralExpr -> NeutralExpr -> Boolean
caseOfCaseFits pairs def body =
  let
    cap = if allArmsKnownCtor pairs def then 256 else Budget.caseOfCaseMaxNodes
  in
    exprSizeCap cap body < cap

allArmsKnownCtor :: NEA.NonEmptyArray (Pair NeutralExpr) -> NeutralExpr -> Boolean
allArmsKnownCtor pairs def =
  NEA.all (\(Pair _ b) -> armIsKnownCtor b) pairs && armIsKnownCtor def
  where
  armIsKnownCtor e = case peel e of
    CtorSaturated _ _ _ _ _ -> true
    Var q -> isKnownNullaryCtor q
    Fail _ -> true
    Let _ _ _ inner -> armIsKnownCtor inner
    Branch ps d -> NEA.all (\(Pair _ b) -> armIsKnownCtor b) ps && armIsKnownCtor d
    _ -> false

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
    Var (Qualified (Just (ModuleName "Record.Unsafe")) (Ident "unsafeGet")) -> true
    Update base _ | isRecOrUpdate (peel base) -> true
    App fn _ | Fail _ <- peel fn -> true
    App fn _ | Branch _ _ <- peel fn -> true
    App fn _ | Let _ _ _ _ <- peel fn -> true
    Abs _ _ | canEtaLift (NeutralExpr syn) -> true
    PrimOp (Op1 (OpIsTag _) arg) | isCoreUnaryCtorApp arg -> true
    Accessor target (GetCtorField _ _ _ _ _ 0) | isCoreUnaryCtorApp target -> true
    Branch pairs def ->
      NEA.any
        (\(Pair c b) -> isJust (matchIdentityCtorArm c b) || exprHasTrigger c || exprHasTrigger b)
        pairs
        || exprHasTrigger def
    Let _ _ _ _ | hasSinkCandidate (NeutralExpr syn) -> true
    other -> syntaxAny exprHasTrigger other
