-- | General bounded typed-AST (`NeutralExpr`) simplifier run after `StaticSpec`.
-- | Performs capture-avoiding beta-reduction, record/update/constructor projection,
-- | tag & boolean folding, constant-branch collapsing, copy propagation,
-- | single-use / small lambda inlining, record/ctor let deforestation, and
-- | bounded case-of-case commuting.
module Purjs.TastPass.Simplify
  ( optimize
  ) where

import Prelude

import Control.Monad.State (State, evalState)
import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Foldable (all, any, foldr)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Purjs.Budget as Budget
import Purjs.Foreign.PureFfi (PureFfiMap)
import Purjs.TastPass.Common.Freshen (freshLevel, freshenAbsM, freshenBindersM)
import Purjs.TastPass.Common.NeutralExpr (Binder, bounded, collectFlatApps, local, peel)
import Purjs.TastPass.Common.Scope
  ( allNonShadowedTracking
  , bindsLevel
  , countLevelCap
  , exprSizeCap
  , freeLevels
  , hasFreeLevel
  , maxLevel
  , renameLevel
  , replaceLevelWithExpr
  , traverseNonShadowed
  )
import Purjs.TastPass.Simplify.Rules
  ( isPartialTraverseArray
  , mergeRecordUpdate
  , simplifyIdentityCtorArm
  , tryApplyPureFfi
  )
import Purjs.TastPass.StaticSpec.Support (hasEffects, hasLetRec)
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
  , BackendSyntax(..)
  , Level
  , Pair(..)
  )

type SimplifyEnv =
  { pureFfi :: PureFfiMap
  , pureArities :: Map (Qualified Ident) Int
  }

optimize :: PureFfiMap -> Map (Qualified Ident) Int -> BackendModule -> BackendModule
optimize pureFfi pureArities mod =
  let
    env = { pureFfi, pureArities }
  in
    mod
      { bindings = map
          ( \g -> g
              { bindings = map
                  ( \(Tuple ident expr) ->
                      if not (bounded Budget.scanNodes expr) then Tuple ident expr
                      else Tuple ident
                        (evalState (simplifyExpr env Budget.simplifyDepth expr) (maxLevel expr + 1))
                  )
                  g.bindings
              }
          )
          mod.bindings
      }

simplifyExpr :: SimplifyEnv -> Int -> NeutralExpr -> State Int NeutralExpr
simplifyExpr env fuel expr@(NeutralExpr syntax)
  | fuel <= 0 = pure expr
  | otherwise = do
      descended <- NeutralExpr <$> traverse (simplifyExpr env fuel) syntax
      step env fuel descended

step :: SimplifyEnv -> Int -> NeutralExpr -> State Int NeutralExpr
step env fuel expr@(NeutralExpr syntax)
  | fuel <= 0 = pure expr
  | otherwise = case syntax of
      App fn args -> stepApp env fuel expr fn args
      UncurriedApp fn args -> stepUncurriedApp env fuel expr fn args
      Accessor target acc -> stepAccessor env fuel expr target acc
      Update base props ->
        case mergeRecordUpdate (isPureVal env) base props of
          Just merged -> pure merged
          Nothing -> pure expr
      PrimOp op -> pure (stepPrimOp env expr op)
      Branch pairs def -> stepBranch env fuel expr pairs def
      Let ident lvl val body -> stepLet env fuel ident lvl val body
      Abs p1 (NeutralExpr (Abs p2 body)) ->
        pure (NeutralExpr (Abs (p1 <> p2) body))
      Abs p1 (NeutralExpr (LetRec lvl binds (NeutralExpr (Local mbId lvl'))))
        | [ Tuple goId (NeutralExpr (Abs innerPs _)) ] <- NEA.toArray binds
        , lvl == lvl'
        , mbId == Just goId -> do
            outerInner <- traverse (\(Tuple id _) -> Tuple id <$> freshLevel) innerPs
            let argRefs = map (\(Tuple id l) -> NeutralExpr (Local id l)) outerInner
            pure
              ( NeutralExpr
                  ( Abs (p1 <> outerInner)
                      ( NeutralExpr
                          ( LetRec lvl binds
                              (NeutralExpr (App (NeutralExpr (Local mbId lvl)) argRefs))
                          )
                      )
                  )
              )
      _ -> pure expr

stepApp
  :: SimplifyEnv
  -> Int
  -> NeutralExpr
  -> NeutralExpr
  -> NEA.NonEmptyArray NeutralExpr
  -> State Int NeutralExpr
stepApp env fuel expr fn args =
  tryApplyPureFfi env.pureFfi (isPureVal env) fn args >>= case _ of
    Just rewritten -> simplifyExpr env (fuel - 1) rewritten
    Nothing -> case peel fn of
      Fail msg -> pure (NeutralExpr (Fail msg))
      App fn0 args0 ->
        stepApp env fuel (NeutralExpr (App fn0 (args0 <> args))) fn0 (args0 <> args)
      Abs params body -> do
        Tuple params' body' <- freshenAbsM params body
        let pArr = NEA.toArray params'
        let aArr = NEA.toArray args
        let m = A.length pArr
        let n = A.length aArr
        if m == n then
          stepWrapLets env (fuel - 1) (A.zip pArr aArr) body'
        else if n > m then do
          let
            remArgs = NEA.fromArray (A.drop m aArr)
          inner <- case remArgs of
            Just ne -> step env (fuel - 1) (NeutralExpr (App body' ne))
            Nothing -> pure body'
          stepWrapLets env (fuel - 1) (A.zip pArr (A.take m aArr)) inner
        else do
          let
            remParams = NEA.fromArray (A.drop n pArr)
            wrapped = case remParams of
              Just ne -> NeutralExpr (Abs ne body')
              Nothing -> body'
          stepWrapLets env (fuel - 1) (A.zip (A.take n pArr) aArr) wrapped
      Let id l v inner -> do
        let argsFree = any (hasFreeLevel l) args
        Tuple l' inner' <-
          if argsFree then do
            fresh <- freshLevel
            pure (Tuple fresh (renameLevel l fresh inner))
          else pure (Tuple l inner)
        applied <- step env (fuel - 1) (NeutralExpr (App inner' args))
        stepLet env (fuel - 1) id l' v applied
      Branch pairs def
        | NEA.length pairs <= Budget.caseOfCaseMaxArms
        , all (isPureVal env) args -> do
            let
              bindArg a =
                if isCheapAtom a then pure { bind: Nothing, ref: a }
                else do
                  l <- freshLevel
                  pure
                    { bind: Just (Tuple (Tuple Nothing l) a), ref: NeutralExpr (Local Nothing l) }
            prepared <- traverse bindArg (NEA.toArray args)
            let binds = A.mapMaybe _.bind prepared
            let argRefs = map _.ref prepared
            case NEA.fromArray argRefs of
              Nothing -> pure expr
              Just neRefs -> do
                pairs' <- traverse
                  (\(Pair c b) -> Pair c <$> step env (fuel - 1) (NeutralExpr (App b neRefs)))
                  pairs
                def' <- step env (fuel - 1) (NeutralExpr (App def neRefs))
                br <- stepBranch env (fuel - 1) (NeutralExpr (Branch pairs' def')) pairs' def'
                stepWrapLets env (fuel - 1) binds br
      _ -> pure expr

stepUncurriedApp
  :: SimplifyEnv -> Int -> NeutralExpr -> NeutralExpr -> Array NeutralExpr -> State Int NeutralExpr
stepUncurriedApp env fuel expr fn args = case peel fn of
  UncurriedAbs params body | A.length params == A.length args -> case NEA.fromArray params of
    Just neParams -> do
      Tuple params' body' <- freshenAbsM neParams body
      stepWrapLets env (fuel - 1) (A.zip (NEA.toArray params') args) body'
    Nothing -> pure body
  _ -> pure expr

stepWrapLets
  :: SimplifyEnv -> Int -> Array (Tuple Binder NeutralExpr) -> NeutralExpr -> State Int NeutralExpr
stepWrapLets env fuel binds body =
  foldr
    ( \(Tuple (Tuple mbId lvl) arg) accM -> do
        acc <- accM
        stepLet env fuel mbId lvl arg acc
    )
    (pure body)
    binds

stepAccessor
  :: SimplifyEnv -> Int -> NeutralExpr -> NeutralExpr -> BackendAccessor -> State Int NeutralExpr
stepAccessor env fuel expr target acc = case peel target of
  Let id l v inner -> do
    proj <- step env (fuel - 1) (NeutralExpr (Accessor inner acc))
    stepLet env (fuel - 1) id l v proj
  Branch pairs def | NEA.length pairs <= Budget.caseOfCaseMaxArms -> do
    pairs' <- traverse
      (\(Pair c b) -> Pair c <$> step env (fuel - 1) (NeutralExpr (Accessor b acc)))
      pairs
    def' <- step env (fuel - 1) (NeutralExpr (Accessor def acc))
    stepBranch env (fuel - 1) (NeutralExpr (Branch pairs' def')) pairs' def'
  Lit (LitRecord props) | GetProp prop <- acc ->
    case A.find (\(Prop k _) -> k == prop) props of
      Just (Prop _ v)
        | A.all (\(Prop k other) -> k == prop || isPureVal env other) props ->
            pure v
      _ -> pure expr
  Update base props | GetProp prop <- acc ->
    case A.find (\(Prop k _) -> k == prop) props of
      Just (Prop _ v)
        | isPureVal env base && A.all (\(Prop k other) -> k == prop || isPureVal env other) props ->
            pure v
      Nothing
        | A.all (\(Prop _ other) -> isPureVal env other) props ->
            step env (fuel - 1) (NeutralExpr (Accessor base acc))
      _ -> pure expr
  CtorSaturated _ _ _ _ fields | GetCtorField _ _ _ _ _ idx <- acc ->
    case A.index fields idx of
      Just (Tuple _ v)
        | allOtherPure idx fields -> pure v
      _ -> pure expr
  App fn args
    | GetCtorField q' _ _ _ _ 0 <- acc
    , Var q <- peel fn
    , q == q'
    , isCoreUnaryCtor q
    , [ v ] <- NEA.toArray args ->
        pure v
  _ -> pure expr
  where
  allOtherPure idx fs = A.all identity
    (A.mapWithIndex (\i (Tuple _ e) -> i == idx || isPureVal env e) fs)

stepPrimOp :: SimplifyEnv -> NeutralExpr -> BackendOperator NeutralExpr -> NeutralExpr
stepPrimOp env expr = case _ of
  Op1 (OpIsTag tag) arg -> case peel arg of
    CtorSaturated q _ _ _ fields | A.all (\(Tuple _ v) -> isPureVal env v) fields ->
      NeutralExpr (Lit (LitBoolean (q == tag)))
    App fn args
      | Var q <- peel fn
      , isCoreUnaryCtor q
      , [ v ] <- NEA.toArray args
      , isPureVal env v ->
          NeutralExpr (Lit (LitBoolean (q == tag)))
    Var q | q == tag ->
      NeutralExpr (Lit (LitBoolean true))
    _ -> expr
  Op1 OpBooleanNot arg -> case peel arg of
    Lit (LitBoolean b) -> NeutralExpr (Lit (LitBoolean (not b)))
    _ -> expr
  Op2 OpBooleanAnd a b -> case peel a, peel b of
    Lit (LitBoolean true), _ -> b
    Lit (LitBoolean false), _ -> NeutralExpr (Lit (LitBoolean false))
    _, Lit (LitBoolean true) -> a
    _, _ -> expr
  Op2 OpBooleanOr a b -> case peel a, peel b of
    Lit (LitBoolean false), _ -> b
    Lit (LitBoolean true), _ -> NeutralExpr (Lit (LitBoolean true))
    _, Lit (LitBoolean false) -> a
    _, _ -> expr
  _ -> expr

stepBranch
  :: SimplifyEnv
  -> Int
  -> NeutralExpr
  -> NEA.NonEmptyArray (Pair NeutralExpr)
  -> NeutralExpr
  -> State Int NeutralExpr
stepBranch env fuel _ pairs def =
  let
    go acc arr = case A.uncons arr of
      Nothing -> { kept: acc, hitTrue: Nothing }
      Just { head: Pair c b, tail } ->
        let
          b' = simplifyIdentityCtorArm c b
        in
          case peel c of
            Lit (LitBoolean false) -> go acc tail
            Lit (LitBoolean true) -> { kept: acc, hitTrue: Just b' }
            _ -> go (A.snoc acc (Pair c b')) tail
    res = go [] (NEA.toArray pairs)
  in
    case res.kept, res.hitTrue of
      [], Just b -> simplifyExpr env (fuel - 1) b
      [], Nothing -> simplifyExpr env (fuel - 1) def
      ks, Just b -> case NEA.fromArray ks of
        Just ne -> pure (NeutralExpr (Branch ne b))
        Nothing -> simplifyExpr env (fuel - 1) b
      ks, Nothing ->
        let
          curBranch = case NEA.fromArray ks of
            Just ne -> NeutralExpr (Branch ne def)
            Nothing -> def
        in
          case curBranch of
            NeutralExpr (Branch ps d) -> floatCommonBranchAbs env fuel ps d curBranch
            _ -> pure curBranch

-- | Float common outer `Abs` parameters out of a `Branch` when every arm
-- | returns a lambda and all branch conditions are pure. Raises recursive
-- | function arity (e.g. specialized MTL/Reader/State loops) to unlock TCO.
floatCommonBranchAbs
  :: SimplifyEnv
  -> Int
  -> NEA.NonEmptyArray (Pair NeutralExpr)
  -> NeutralExpr
  -> NeutralExpr
  -> State Int NeutralExpr
floatCommonBranchAbs env fuel pairs def orig
  | fuel <= 0 = pure orig
  | not (NEA.all (\(Pair c _) -> isPureVal env c) pairs) = pure orig
  | otherwise =
      case traverse (\(Pair c b) -> Tuple c <$> peelAbsArm b) (NEA.toArray pairs), peelAbsArm def of
        Just armList, Just defArm ->
          let
            minArity = A.foldl (\m (Tuple _ a) -> min m (A.length a.params))
              (A.length defArm.params)
              armList
          in
            if minArity < 1 then pure orig
            else do
              freshParams <- traverse (\(Tuple mbId _) -> Tuple mbId <$> freshLevel)
                (A.take minArity defArm.params)
              let
                rebindArm arm =
                  let
                    taken = A.take minArity arm.params
                    leftover = A.drop minArity arm.params
                    subbed = A.foldl
                      (\e (Tuple (Tuple _ oldL) (Tuple _ newL)) -> renameLevel oldL newL e)
                      arm.body
                      (A.zip taken freshParams)
                  in
                    case NEA.fromArray leftover of
                      Just ne -> NeutralExpr (Abs ne subbed)
                      Nothing -> subbed
              case
                NEA.fromArray freshParams,
                NEA.fromArray (map (\(Tuple c a) -> Pair c (rebindArm a)) armList)
                of
                Just neParams, Just nePairs -> do
                  let newBranch = NeutralExpr (Branch nePairs (rebindArm defArm))
                  simplified <- simplifyExpr env (fuel - 1) newBranch
                  pure (NeutralExpr (Abs neParams simplified))
                _, _ -> pure orig
        _, _ -> pure orig
      where
      peelAbsArm e = case peel e of
        Abs ps b ->
          let
            arr = NEA.toArray ps
          in
            case peelAbsArm b of
              Just inner -> Just { params: arr <> inner.params, body: inner.body }
              Nothing -> Just { params: arr, body: b }
        _ -> Nothing

stepLet
  :: SimplifyEnv
  -> Int
  -> Maybe Ident
  -> Level
  -> NeutralExpr
  -> NeutralExpr
  -> State Int NeutralExpr
stepLet env fuel ident lvl val body
  | fuel <= 0 = pure (NeutralExpr (Let ident lvl val body))
  | local lvl body = pure val
  | not (hasFreeLevel lvl body) && isPureVal env val = pure body
  | isAtomicSub val body = do
      let subbed = replaceLevelWithExpr lvl val body
      simplifyExpr env (fuel - 1) subbed
  | isPartialTraverseArray val
      && countLevelCap 2 lvl body == 1
      && allUsesAreCalls lvl (freeLevels val) body = do
      subbed <- replaceWithFreshM lvl val body
      simplifyExpr env (fuel - 1) subbed
  | otherwise = case peel val of
      Let id2 l2 v1 v2 -> do
        Tuple l2' v2' <-
          if l2 == lvl || hasFreeLevel l2 body then do
            fresh <- freshLevel
            pure (Tuple fresh (renameLevel l2 fresh v2))
          else pure (Tuple l2 v2)
        inner <- stepLet env (fuel - 1) ident lvl v2' body
        stepLet env (fuel - 1) id2 l2' v1 inner
      Lit (LitRecord _) ->
        tryInlineProjected env fuel ident lvl val body
      CtorSaturated _ _ _ _ _ ->
        tryInlineProjected env fuel ident lvl val body
      Abs _ _ ->
        tryInlineLambda env fuel ident lvl val body
      UncurriedAbs _ _ ->
        tryInlineLambda env fuel ident lvl val body
      Branch pairs def
        | NEA.length pairs <= Budget.caseOfCaseMaxArms
        , exprSizeCap Budget.caseOfCaseMaxNodes body < Budget.caseOfCaseMaxNodes
        , bodyInspects lvl body -> do
            let
              commuteArm b = do
                bodyFresh <- freshenBindersM body
                stepLet env (fuel - 1) ident lvl b bodyFresh
            pairs' <- traverse (\(Pair c b) -> Pair c <$> commuteArm b) pairs
            def' <- commuteArm def
            stepBranch env (fuel - 1) (NeutralExpr (Branch pairs' def')) pairs' def'
      _ ->
        pure (NeutralExpr (Let ident lvl val body))

tryInlineProjected
  :: SimplifyEnv
  -> Int
  -> Maybe Ident
  -> Level
  -> NeutralExpr
  -> NeutralExpr
  -> State Int NeutralExpr
tryInlineProjected env fuel ident lvl val body =
  let
    fvs = freeLevels val
  in
    if
      isPureVal env val
        && bounded Budget.inlineBody val
        && onlyProjectedOrTagChecked lvl fvs body then do
      subbed <- replaceWithFreshM lvl val body
      simplifyExpr env (fuel - 1) subbed
    else
      pure (NeutralExpr (Let ident lvl val body))

tryInlineLambda
  :: SimplifyEnv
  -> Int
  -> Maybe Ident
  -> Level
  -> NeutralExpr
  -> NeutralExpr
  -> State Int NeutralExpr
tryInlineLambda env fuel ident lvl val body =
  let
    uses = countLevelCap (Budget.smallInlineMaxUses + 1) lvl body
    fvs = freeLevels val
    canInline =
      bounded Budget.inlineBody val
        && not (hasLetRec val)
        &&
          ( (uses == 1 && not (capturesAny lvl fvs body))
              ||
                ( uses <= Budget.smallInlineMaxUses
                    && exprSizeCap Budget.smallInlineMaxNodes val < Budget.smallInlineMaxNodes
                    && allUsesAreCalls lvl fvs body
                )
          )
  in
    if canInline then do
      subbed <- replaceWithFreshM lvl val body
      simplifyExpr env (fuel - 1) subbed
    else
      pure (NeutralExpr (Let ident lvl val body))

replaceWithFreshM :: Level -> NeutralExpr -> NeutralExpr -> State Int NeutralExpr
replaceWithFreshM target replacement = go
  where
  go (NeutralExpr syntax) = case syntax of
    Local _ l | l == target -> freshenBindersM replacement
    other -> traverseNonShadowed target go other

isCoreUnaryCtor :: Qualified Ident -> Boolean
isCoreUnaryCtor = case _ of
  Qualified (Just (ModuleName "Data.Either")) (Ident "Right") -> true
  Qualified (Just (ModuleName "Data.Either")) (Ident "Left") -> true
  Qualified (Just (ModuleName "Data.Maybe")) (Ident "Just") -> true
  _ -> false

isPureVal :: SimplifyEnv -> NeutralExpr -> Boolean
isPureVal env expr = not (hasEffects expr) && not (hasLetRec expr) && go expr
  where
  go (NeutralExpr syntax) = case syntax of
    Var _ -> true
    Local _ _ -> true
    CtorDef _ _ _ _ -> true
    PrimUndefined -> true
    Lit (LitArray xs) -> A.all go xs
    Lit (LitRecord ps) -> A.all (\(Prop _ v) -> go v) ps
    Lit _ -> true
    Abs _ _ -> true
    UncurriedAbs _ _ -> true
    Typed _ e -> go e
    TypeApp e _ -> go e
    Accessor e _ -> go e
    Update e ps -> go e && A.all (\(Prop _ v) -> go v) ps
    CtorSaturated _ _ _ _ fs -> A.all (\(Tuple _ v) -> go v) fs
    PrimOp (Op1 _ a) -> go a
    PrimOp (Op2 _ a b) -> go a && go b
    App fn args
      | Var q <- peel fn
      , Just arity <- Map.lookup q env.pureArities
      , NEA.length args < arity ->
          NEA.all go args
    _ -> false

isCheapAtom :: NeutralExpr -> Boolean
isCheapAtom e = case peel e of
  Var _ -> true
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
  Lit (LitInt _) -> true
  Lit (LitNumber _) -> true
  Lit (LitBoolean _) -> true
  Lit (LitChar _) -> true
  Lit (LitString _) -> true
  Local _ l2 -> not (bindsLevel l2 body)
  _ -> false

capturesAny :: Level -> Set Level -> NeutralExpr -> Boolean
capturesAny target fvs = not <<< go false
  where
  go shadowed (NeutralExpr syntax) = case syntax of
    Local _ l -> l /= target || not shadowed
    other -> allNonShadowedTracking target fvs shadowed go other

allUsesAreCalls :: Level -> Set Level -> NeutralExpr -> Boolean
allUsesAreCalls target fvs = go false
  where
  go shadowed expr@(NeutralExpr syntax) = case syntax of
    Local _ l -> l /= target
    App _ _
      | Tuple head callArgs <- collectFlatApps expr
      , Local _ l <- peel head
      , l == target ->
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
