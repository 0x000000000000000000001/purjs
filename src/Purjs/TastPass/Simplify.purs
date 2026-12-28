-- | General bounded typed-AST (`NeutralExpr`) simplifier run after `StaticSpec`.
-- | Performs capture-avoiding beta-reduction, record/update/constructor projection,
-- | tag & boolean folding, constant-branch collapsing, copy propagation,
-- | single-use / small lambda inlining, record/ctor let deforestation, and
-- | bounded case-of-case commuting.
-- |
-- | Uses direct uncurried state-threading and sharing-preserving `Maybe`
-- | traversals (zero `Control.Monad.State` / `Traversable` closure overhead and
-- | lazy `maxLevel` computation).
module Purjs.TastPass.Simplify
  ( optimize
  , optimizeTracked
  , collectLocalArities
  ) where

import Prelude

import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Foldable (all, any, foldl, foldr)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), isJust)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.Budget as Budget
import Purjs.Foreign.PureFfi (PureFfiMap)
import Purjs.TastPass.Common.Freshen (freshenAbsDirect, freshenBindersDirect)
import Purjs.TastPass.Common.NeutralExpr (Binder, bounded, local, peel)
import Purjs.TastPass.Common.Scope
  ( countLevelCap
  , exprSizeCap
  , freeLevels
  , hasFreeLevel
  , maxLevel
  , renameLevelWithIdent
  , replaceLevelWithExpr
  , stateNonShadowedOpt
  )
import Purjs.TastPass.Common.ScopeWalk (stateArray, stateNea, stateSyntaxOpt)
import Purjs.TastPass.Simplify.EtaLift as EtaLift
import Purjs.TastPass.Simplify.Predicates
  ( allUsesAreCalls
  , bodyInspects
  , capturesAny
  , isAtomicSub
  , isCheapAtom
  , isCoreUnaryCtor
  , isPurePartialApp
  , onlyProjectedOrTagChecked
  )
import Purjs.TastPass.Simplify.Rules as Rules
import Purjs.TastPass.Simplify.Sink as Sink
import Purjs.TastPass.StaticSpec.Support (hasEffects, hasLetRec)
import PureScript.Backend.Optimizer.Convert (BackendBindingGroup, BackendModule)
import PureScript.Backend.Optimizer.CoreFn
  ( Ident
  , Literal(..)
  , ModuleName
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
  , Level(..)
  , Pair(..)
  )

type SimplifyEnv =
  { pureFfi :: PureFfiMap
  , pureArities :: Map (Qualified Ident) Int
  }

optimize :: PureFfiMap -> Map (Qualified Ident) Int -> BackendModule -> BackendModule
optimize pureFfi pureArities mod =
  let
    Tuple _ mod' = optimizeTracked pureFfi pureArities Map.empty Set.empty mod
  in
    mod'

collectLocalArities
  :: ModuleName
  -> Array (BackendBindingGroup Ident NeutralExpr)
  -> Map (Qualified Ident) Int
collectLocalArities modName groups =
  foldl
    ( \acc g -> foldl
        ( \a (Tuple ident e) -> case peelAbsArity e of
            n | n > 0 -> Map.insert (Qualified (Just modName) ident) n a
            _ -> a
        )
        acc
        g.bindings
    )
    Map.empty
    groups
  where
  peelAbsArity e = case peel e of
    Abs ps inner -> NEA.length ps + peelAbsArity inner
    _ -> 0

optimizeTracked
  :: PureFfiMap
  -> Map (Qualified Ident) Int
  -> Map (Qualified Ident) Int
  -> Set Ident
  -> BackendModule
  -> Tuple (Tuple (Map (Qualified Ident) Int) (Set Ident)) BackendModule
optimizeTracked pureFfi pureArities prevLocalArities clean0 mod =
  let
    lifted = EtaLift.etaLiftGroups mod.bindings
    localArities = collectLocalArities mod.name lifted
    effectiveClean =
      if Set.isEmpty clean0 || localArities /= prevLocalArities then Set.empty
      else clean0
    env = { pureFfi, pureArities: Map.union localArities pureArities }
    stepGroup cleanAcc g =
      let
        stepBind cl (Tuple ident expr)
          | Set.member ident cl = Tuple cl (Tuple ident expr)
          | not (bounded Budget.scanNodes expr) = Tuple (Set.insert ident cl) (Tuple ident expr)
          | otherwise = case simplifyExprOpt env expr Budget.simplifyDepth (-1) expr of
              Nothing -> Tuple (Set.insert ident cl) (Tuple ident expr)
              Just (Tuple _ expr') -> Tuple cl (Tuple ident expr')
        Tuple cleanAcc' bs' = stateArray stepBind cleanAcc g.bindings
      in
        Tuple cleanAcc' (g { bindings = bs' })
    Tuple clean1 groups' = stateArray stepGroup effectiveClean lifted
    finalLocalArities = collectLocalArities mod.name groups'
    finalClean =
      if finalLocalArities == localArities then clean1
      else Set.empty
  in
    Tuple (Tuple finalLocalArities finalClean) (mod { bindings = groups' })

allocLvl :: NeutralExpr -> Int -> Tuple Int Level
allocLvl root n
  | n < 0 =
      let
        m = maxLevel root + 1
      in
        Tuple (m + 1) (Level m)
  | otherwise = Tuple (n + 1) (Level n)

ensureNextLvl :: NeutralExpr -> Int -> Int
ensureNextLvl root n
  | n < 0 = maxLevel root + 1
  | otherwise = n

simplifyExprVal :: SimplifyEnv -> NeutralExpr -> Int -> Int -> NeutralExpr -> Tuple Int NeutralExpr
simplifyExprVal env root fuel n0 expr = case simplifyExprOpt env root fuel n0 expr of
  Nothing -> Tuple n0 expr
  Just res -> res

simplifyExprOpt
  :: SimplifyEnv -> NeutralExpr -> Int -> Int -> NeutralExpr -> Maybe (Tuple Int NeutralExpr)
simplifyExprOpt env root fuel n0 expr@(NeutralExpr syntax)
  | fuel <= 0 = Nothing
  | otherwise = case stateSyntaxOpt (simplifyExprOpt env root fuel) n0 syntax of
      Nothing -> stepOpt env root fuel n0 expr
      Just (Tuple n1 syntax') ->
        let
          descended = NeutralExpr syntax'
        in
          case stepOpt env root fuel n1 descended of
            Nothing -> Just (Tuple n1 descended)
            Just res -> Just res

stepVal :: SimplifyEnv -> NeutralExpr -> Int -> Int -> NeutralExpr -> Tuple Int NeutralExpr
stepVal env root fuel n0 expr = case stepOpt env root fuel n0 expr of
  Nothing -> Tuple n0 expr
  Just res -> res

stepOpt
  :: SimplifyEnv -> NeutralExpr -> Int -> Int -> NeutralExpr -> Maybe (Tuple Int NeutralExpr)
stepOpt env root fuel n0 (NeutralExpr syntax)
  | fuel <= 0 = Nothing
  | otherwise = case syntax of
      App fn args -> stepAppOpt env root fuel n0 fn args
      UncurriedApp fn args -> stepUncurriedAppOpt env root fuel n0 fn args
      Accessor target acc -> stepAccessorOpt env root fuel n0 target acc
      Update base props -> case Rules.mergeRecordUpdate (isPureVal env) base props of
        Just merged -> Just (Tuple n0 merged)
        Nothing -> Nothing
      PrimOp op -> case stepPrimOpOpt env op of
        Just folded -> Just (Tuple n0 folded)
        Nothing -> Nothing
      Branch pairs def -> stepBranchOpt env root fuel n0 pairs def
      Let ident lvl val body -> stepLetOpt env root fuel n0 ident lvl val body
      Abs p1 (NeutralExpr (Abs p2 body)) ->
        Just (Tuple n0 (NeutralExpr (Abs (p1 <> p2) body)))
      Abs p1 (NeutralExpr (LetRec lvl binds (NeutralExpr (Local mbId lvl'))))
        | [ Tuple goId (NeutralExpr (Abs innerPs _)) ] <- NEA.toArray binds
        , lvl == lvl'
        , mbId == Just goId ->
            let
              Tuple n1 outerInner = stateNea
                (\n (Tuple id _) -> let Tuple n' l = allocLvl root n in Tuple n' (Tuple id l))
                n0
                innerPs
              argRefs = map (\(Tuple id l) -> NeutralExpr (Local id l)) outerInner
            in
              Just
                ( Tuple n1
                    ( NeutralExpr
                        ( Abs (p1 <> outerInner)
                            ( NeutralExpr
                                ( LetRec lvl binds
                                    (NeutralExpr (App (NeutralExpr (Local mbId lvl)) argRefs))
                                )
                            )
                        )
                    )
                )
      _ -> Nothing

stepAppOpt
  :: SimplifyEnv
  -> NeutralExpr
  -> Int
  -> Int
  -> NeutralExpr
  -> NEA.NonEmptyArray NeutralExpr
  -> Maybe (Tuple Int NeutralExpr)
stepAppOpt env root fuel n0 fn args =
  case Rules.tryApplyPureFfiDirect env.pureFfi (isPureVal env) (allocLvl root) n0 fn args of
    Just (Tuple n1 rewritten) -> Just (simplifyExprVal env root (fuel - 1) n1 rewritten)
    Nothing -> case peel fn of
      Fail msg -> Just (Tuple n0 (NeutralExpr (Fail msg)))
      App fn0 args0 ->
        let
          mergedArgs = args0 <> args
        in
          case stepAppOpt env root fuel n0 fn0 mergedArgs of
            Just res -> Just res
            Nothing -> Just (Tuple n0 (NeutralExpr (App fn0 mergedArgs)))
      Abs params body ->
        let
          Tuple n1 (Tuple params' body') = freshenAbsDirect (ensureNextLvl root n0) params body
          pArr = NEA.toArray params'
          aArr = NEA.toArray args
          m = A.length pArr
          n = A.length aArr
        in
          if m == n then
            Just (stepWrapLets env root (fuel - 1) n1 (A.zip pArr aArr) body')
          else if n > m then
            let
              Tuple n2 inner = case NEA.fromArray (A.drop m aArr) of
                Just ne -> stepVal env root (fuel - 1) n1 (NeutralExpr (App body' ne))
                Nothing -> Tuple n1 body'
            in
              Just (stepWrapLets env root (fuel - 1) n2 (A.zip pArr (A.take m aArr)) inner)
          else
            let
              wrapped = case NEA.fromArray (A.drop n pArr) of
                Just ne -> NeutralExpr (Abs ne body')
                Nothing -> body'
            in
              Just (stepWrapLets env root (fuel - 1) n1 (A.zip (A.take n pArr) aArr) wrapped)
      Let id l v inner ->
        let
          argsFree = any (hasFreeLevel l) args
          Tuple n1 (Tuple l' inner') =
            if argsFree then
              let
                Tuple nf fresh = allocLvl root n0
              in
                Tuple nf (Tuple fresh (renameLevelWithIdent l id fresh inner))
            else Tuple n0 (Tuple l inner)
          Tuple n2 applied = stepVal env root (fuel - 1) n1 (NeutralExpr (App inner' args))
        in
          Just (stepLetVal env root (fuel - 1) n2 id l' v applied)
      Branch pairs def
        | NEA.length pairs <= Budget.caseOfCaseMaxArms
        , all (isPureVal env) args ->
            let
              bindArg n a =
                if isCheapAtom a then Tuple n { bind: Nothing, ref: a }
                else
                  let
                    Tuple n' l = allocLvl root n
                  in
                    Tuple n'
                      { bind: Just (Tuple (Tuple Nothing l) a)
                      , ref: NeutralExpr (Local Nothing l)
                      }
              Tuple n1 prepared = stateArray bindArg n0 (NEA.toArray args)
              binds = A.mapMaybe _.bind prepared
              argRefs = map _.ref prepared
            in
              case NEA.fromArray argRefs of
                Nothing -> Nothing
                Just neRefs ->
                  let
                    Tuple n2 pairs' = stateNea
                      ( \n (Pair c b) ->
                          let
                            Tuple n' b' = stepVal env root (fuel - 1) n (NeutralExpr (App b neRefs))
                          in
                            Tuple n' (Pair c b')
                      )
                      n1
                      pairs
                    Tuple n3 def' = stepVal env root (fuel - 1) n2 (NeutralExpr (App def neRefs))
                    Tuple n4 br = stepBranchVal env root (fuel - 1) n3 pairs' def'
                  in
                    Just (stepWrapLets env root (fuel - 1) n4 binds br)
      _ -> Nothing

stepUncurriedAppOpt
  :: SimplifyEnv
  -> NeutralExpr
  -> Int
  -> Int
  -> NeutralExpr
  -> Array NeutralExpr
  -> Maybe (Tuple Int NeutralExpr)
stepUncurriedAppOpt env root fuel n0 fn args = case peel fn of
  UncurriedAbs params body | A.length params == A.length args -> case NEA.fromArray params of
    Just neParams ->
      let
        Tuple n1 (Tuple params' body') = freshenAbsDirect (ensureNextLvl root n0) neParams body
      in
        Just (stepWrapLets env root (fuel - 1) n1 (A.zip (NEA.toArray params') args) body')
    Nothing -> Just (Tuple n0 body)
  _ -> Nothing

stepWrapLets
  :: SimplifyEnv
  -> NeutralExpr
  -> Int
  -> Int
  -> Array (Tuple Binder NeutralExpr)
  -> NeutralExpr
  -> Tuple Int NeutralExpr
stepWrapLets env root fuel n0 binds body =
  foldr
    ( \(Tuple (Tuple mbId lvl) arg) (Tuple n acc) ->
        stepLetVal env root fuel n mbId lvl arg acc
    )
    (Tuple n0 body)
    binds

stepAccessorOpt
  :: SimplifyEnv
  -> NeutralExpr
  -> Int
  -> Int
  -> NeutralExpr
  -> BackendAccessor
  -> Maybe (Tuple Int NeutralExpr)
stepAccessorOpt env root fuel n0 target acc = case peel target of
  Let id l v inner ->
    let
      Tuple n1 proj = stepVal env root (fuel - 1) n0 (NeutralExpr (Accessor inner acc))
    in
      Just (stepLetVal env root (fuel - 1) n1 id l v proj)
  Branch pairs def | NEA.length pairs <= Budget.caseOfCaseMaxArms ->
    let
      Tuple n1 pairs' = stateNea
        ( \n (Pair c b) ->
            let
              Tuple n' b' = stepVal env root (fuel - 1) n (NeutralExpr (Accessor b acc))
            in
              Tuple n' (Pair c b')
        )
        n0
        pairs
      Tuple n2 def' = stepVal env root (fuel - 1) n1 (NeutralExpr (Accessor def acc))
    in
      Just (stepBranchVal env root (fuel - 1) n2 pairs' def')
  Lit (LitRecord props) | GetProp prop <- acc ->
    case A.find (\(Prop k _) -> k == prop) props of
      Just (Prop _ v)
        | A.all (\(Prop k other) -> k == prop || isPureVal env other) props ->
            Just (Tuple n0 v)
      _ -> Nothing
  Update base props | GetProp prop <- acc ->
    case A.find (\(Prop k _) -> k == prop) props of
      Just (Prop _ v)
        | isPureVal env base && A.all (\(Prop k other) -> k == prop || isPureVal env other) props ->
            Just (Tuple n0 v)
      Nothing
        | A.all (\(Prop _ other) -> isPureVal env other) props ->
            Just (stepVal env root (fuel - 1) n0 (NeutralExpr (Accessor base acc)))
      _ -> Nothing
  CtorSaturated _ _ _ _ fields | GetCtorField _ _ _ _ _ idx <- acc ->
    case A.index fields idx of
      Just (Tuple _ v)
        | allOtherPure idx fields -> Just (Tuple n0 v)
      _ -> Nothing
  App fn args
    | GetCtorField q' _ _ _ _ 0 <- acc
    , Var q <- peel fn
    , q == q'
    , isCoreUnaryCtor q
    , [ v ] <- NEA.toArray args ->
        Just (Tuple n0 v)
  _ -> Nothing
  where
  allOtherPure idx fs = loop 0
    where
    len = A.length fs
    loop i
      | i >= len = true
      | i == idx = loop (i + 1)
      | otherwise = case A.index fs i of
          Nothing -> true
          Just (Tuple _ e) -> isPureVal env e && loop (i + 1)

stepPrimOpOpt :: SimplifyEnv -> BackendOperator NeutralExpr -> Maybe NeutralExpr
stepPrimOpOpt env = case _ of
  Op1 (OpIsTag tag) arg -> case peel arg of
    CtorSaturated q _ _ _ fields | A.all (\(Tuple _ v) -> isPureVal env v) fields ->
      Just (NeutralExpr (Lit (LitBoolean (q == tag))))
    App fn args
      | Var q <- peel fn
      , isCoreUnaryCtor q
      , [ v ] <- NEA.toArray args
      , isPureVal env v ->
          Just (NeutralExpr (Lit (LitBoolean (q == tag))))
    Var q | Just b <- Rules.matchNullaryTag q tag ->
      Just (NeutralExpr (Lit (LitBoolean b)))
    _ -> Nothing
  Op1 OpBooleanNot arg -> case peel arg of
    Lit (LitBoolean b) -> Just (NeutralExpr (Lit (LitBoolean (not b))))
    _ -> Nothing
  Op2 OpBooleanAnd a b -> case peel a, peel b of
    Lit (LitBoolean true), _ -> Just b
    Lit (LitBoolean false), _ -> Just (NeutralExpr (Lit (LitBoolean false)))
    _, Lit (LitBoolean true) -> Just a
    _, _ -> Nothing
  Op2 OpBooleanOr a b -> case peel a, peel b of
    Lit (LitBoolean false), _ -> Just b
    Lit (LitBoolean true), _ -> Just (NeutralExpr (Lit (LitBoolean true)))
    _, Lit (LitBoolean false) -> Just a
    _, _ -> Nothing
  _ -> Nothing

stepBranchVal
  :: SimplifyEnv
  -> NeutralExpr
  -> Int
  -> Int
  -> NEA.NonEmptyArray (Pair NeutralExpr)
  -> NeutralExpr
  -> Tuple Int NeutralExpr
stepBranchVal env root fuel n0 pairs def = case stepBranchOpt env root fuel n0 pairs def of
  Nothing -> Tuple n0 (NeutralExpr (Branch pairs def))
  Just res -> res

stepBranchOpt
  :: SimplifyEnv
  -> NeutralExpr
  -> Int
  -> Int
  -> NEA.NonEmptyArray (Pair NeutralExpr)
  -> NeutralExpr
  -> Maybe (Tuple Int NeutralExpr)
stepBranchOpt env root fuel n0 pairs def =
  let
    arr = NEA.toArray pairs
    len = A.length arr
    scan i
      | i >= len = Nothing
      | otherwise = case A.index arr i of
          Nothing -> Nothing
          Just (Pair c b) ->
            let
              armChanged = case peel c of
                Lit (LitBoolean _) -> true
                _ -> isJust (Rules.matchIdentityCtorArm c b)
            in
              if armChanged then Just (collect i (A.slice 0 i arr))
              else scan (i + 1)
    collect i acc
      | i >= len = { kept: acc, hitTrue: Nothing }
      | otherwise = case A.index arr i of
          Nothing -> { kept: acc, hitTrue: Nothing }
          Just (Pair c b) ->
            let
              b' = Rules.simplifyIdentityCtorArm c b
            in
              case peel c of
                Lit (LitBoolean false) -> collect (i + 1) acc
                Lit (LitBoolean true) -> { kept: acc, hitTrue: Just b' }
                _ -> collect (i + 1) (A.snoc acc (Pair c b'))
  in
    case scan 0 of
      Nothing -> floatCommonBranchAbsOpt env root fuel n0 pairs def
      Just res -> case res.kept, res.hitTrue of
        [], Just b -> Just (simplifyExprVal env root (fuel - 1) n0 b)
        [], Nothing -> Just (simplifyExprVal env root (fuel - 1) n0 def)
        ks, Just b -> case NEA.fromArray ks of
          Just ne -> Just (Tuple n0 (NeutralExpr (Branch ne b)))
          Nothing -> Just (simplifyExprVal env root (fuel - 1) n0 b)
        ks, Nothing -> case NEA.fromArray ks of
          Just ne -> case floatCommonBranchAbsOpt env root fuel n0 ne def of
            Just floated -> Just floated
            Nothing -> Just (Tuple n0 (NeutralExpr (Branch ne def)))
          Nothing -> Just (Tuple n0 def)

-- | Float common outer `Abs` parameters out of a `Branch` when every arm
-- | returns a lambda and all branch conditions are pure. Raises recursive
-- | function arity (e.g. specialized MTL/Reader/State loops) to unlock TCO.
floatCommonBranchAbsOpt
  :: SimplifyEnv
  -> NeutralExpr
  -> Int
  -> Int
  -> NEA.NonEmptyArray (Pair NeutralExpr)
  -> NeutralExpr
  -> Maybe (Tuple Int NeutralExpr)
floatCommonBranchAbsOpt env root fuel n0 pairs def
  | fuel <= 0 = Nothing
  | otherwise =
      case peelAbsArm def of
        Nothing -> Nothing
        Just defArm
          | not (NEA.all (\(Pair c _) -> isPureVal env c) pairs) -> Nothing
          | otherwise -> case collectArms 0 [] of
              Nothing -> Nothing
              Just armList ->
                let
                  minArity = foldl (\m (Tuple _ a) -> min m (A.length a.params))
                    (A.length defArm.params)
                    armList
                in
                  if minArity < 1 then Nothing
                  else
                    let
                      Tuple n1 freshParams = stateArray
                        ( \n (Tuple mbId _) ->
                            let Tuple n' l = allocLvl root n in Tuple n' (Tuple mbId l)
                        )
                        n0
                        (A.take minArity defArm.params)
                      rebindArm arm =
                        let
                          taken = A.take minArity arm.params
                          leftover = A.drop minArity arm.params
                          subbed = foldl
                            ( \e (Tuple (Tuple _ oldL) (Tuple newMb newL)) ->
                                renameLevelWithIdent oldL newMb newL e
                            )
                            arm.body
                            (A.zip taken freshParams)
                        in
                          case NEA.fromArray leftover of
                            Just ne -> NeutralExpr (Abs ne subbed)
                            Nothing -> subbed
                    in
                      case
                        NEA.fromArray freshParams,
                        NEA.fromArray (map (\(Tuple c a) -> Pair c (rebindArm a)) armList)
                        of
                        Just neParams, Just nePairs ->
                          let
                            newBranch = NeutralExpr (Branch nePairs (rebindArm defArm))
                            Tuple n2 simplified = simplifyExprVal env root (fuel - 1) n1 newBranch
                          in
                            Just (Tuple n2 (NeutralExpr (Abs neParams simplified)))
                        _, _ -> Nothing
      where
      arr = NEA.toArray pairs
      len = A.length arr
      collectArms i acc
        | i >= len = Just acc
        | otherwise = case A.index arr i of
            Nothing -> Just acc
            Just (Pair c b) -> case peelAbsArm b of
              Nothing -> Nothing
              Just arm -> collectArms (i + 1) (A.snoc acc (Tuple c arm))

      peelAbsArm e = case peel e of
        Abs ps b ->
          let
            a = NEA.toArray ps
          in
            case peelAbsArm b of
              Just inner -> Just { params: a <> inner.params, body: inner.body }
              Nothing -> Just { params: a, body: b }
        _ -> Nothing

stepLetVal
  :: SimplifyEnv
  -> NeutralExpr
  -> Int
  -> Int
  -> Maybe Ident
  -> Level
  -> NeutralExpr
  -> NeutralExpr
  -> Tuple Int NeutralExpr
stepLetVal env root fuel n0 ident lvl val body =
  case stepLetOpt env root fuel n0 ident lvl val body of
    Nothing -> Tuple n0 (NeutralExpr (Let ident lvl val body))
    Just res -> res

stepLetOpt
  :: SimplifyEnv
  -> NeutralExpr
  -> Int
  -> Int
  -> Maybe Ident
  -> Level
  -> NeutralExpr
  -> NeutralExpr
  -> Maybe (Tuple Int NeutralExpr)
stepLetOpt env root fuel n0 ident lvl val body
  | fuel <= 0 = Nothing
  | local lvl body = Just (Tuple n0 val)
  | isPureVal env val && not (hasFreeLevel lvl body) = Just (Tuple n0 body)
  | isAtomicSub val body =
      let
        subbed = replaceLevelWithExpr lvl val body
      in
        Just (simplifyExprVal env root (fuel - 1) n0 subbed)
  | (Rules.isPartialTraverseArray val || isPurePartialApp (isPureVal env) env.pureArities val)
      && countLevelCap 2 lvl body == 1
      && allUsesAreCalls lvl (freeLevels val) body =
      let
        Tuple n1 subbed = replaceWithFreshDirect root lvl val n0 body
      in
        Just (simplifyExprVal env root (fuel - 1) n1 subbed)
  | otherwise = case peel val of
      Let id2 l2 v1 v2 ->
        let
          Tuple n1 (Tuple l2' v2') =
            if l2 == lvl || hasFreeLevel l2 body then
              let
                Tuple nf fresh = allocLvl root n0
              in
                Tuple nf (Tuple fresh (renameLevelWithIdent l2 id2 fresh v2))
            else Tuple n0 (Tuple l2 v2)
          Tuple n2 inner = stepLetVal env root (fuel - 1) n1 ident lvl v2' body
        in
          Just (stepLetVal env root (fuel - 1) n2 id2 l2' v1 inner)
      Lit (LitRecord _) ->
        tryInlineProjectedOpt env root fuel n0 lvl val body
      CtorSaturated _ _ _ _ _ ->
        tryInlineProjectedOpt env root fuel n0 lvl val body
      App fn args | Var q <- peel fn, isCoreUnaryCtor q, [ _ ] <- NEA.toArray args ->
        tryInlineProjectedOpt env root fuel n0 lvl val body
      Abs _ _ ->
        tryInlineLambdaOpt env root fuel n0 lvl val body
      UncurriedAbs _ _ ->
        tryInlineLambdaOpt env root fuel n0 lvl val body
      Branch pairs def
        | countLevelCap 2 lvl body == 1
            && allUsesAreCalls lvl (freeLevels val) body
            && not (capturesAny lvl (freeLevels val) body)
            && not (hasEffects val)
            && not (hasLetRec val) ->
            let
              Tuple n1 subbed = replaceWithFreshDirect root lvl val n0 body
            in
              Just (simplifyExprVal env root (fuel - 1) n1 subbed)
        | NEA.length pairs <= Budget.caseOfCaseMaxArms
        , Rules.caseOfCaseFits pairs def body
        , bodyInspects lvl body ->
            let
              commuteArm n b =
                let
                  Tuple n1 bodyFresh = freshenBindersDirect (ensureNextLvl root n) body
                in
                  stepLetVal env root (fuel - 1) n1 ident lvl b bodyFresh
              Tuple n1 pairs' = stateNea
                (\n (Pair c b) -> let Tuple n' b' = commuteArm n b in Tuple n' (Pair c b'))
                n0
                pairs
              Tuple n2 def' = commuteArm n1 def
            in
              Just (stepBranchVal env root (fuel - 1) n2 pairs' def')
      _ -> case Sink.trySinkLetIntoBranch ident lvl val body of
        Just sunk -> Just (simplifyExprVal env root (fuel - 1) n0 sunk)
        Nothing -> Nothing

tryInlineProjectedOpt
  :: SimplifyEnv
  -> NeutralExpr
  -> Int
  -> Int
  -> Level
  -> NeutralExpr
  -> NeutralExpr
  -> Maybe (Tuple Int NeutralExpr)
tryInlineProjectedOpt env root fuel n0 lvl val body =
  if
    isPureVal env val
      && bounded Budget.inlineBody val
      && onlyProjectedOrTagChecked lvl (freeLevels val) body then
    let
      Tuple n1 subbed = replaceWithFreshDirect root lvl val n0 body
    in
      Just (simplifyExprVal env root (fuel - 1) n1 subbed)
  else
    Nothing

tryInlineLambdaOpt
  :: SimplifyEnv
  -> NeutralExpr
  -> Int
  -> Int
  -> Level
  -> NeutralExpr
  -> NeutralExpr
  -> Maybe (Tuple Int NeutralExpr)
tryInlineLambdaOpt env root fuel n0 lvl val body
  | not (bounded Budget.inlineBody val) = Nothing
  | otherwise =
      let
        uses = countLevelCap (Budget.smallInlineMaxUses + 1) lvl body
        canInline =
          if uses == 1 then not (capturesAny lvl (freeLevels val) body)
          else
            uses > 0 && uses <= Budget.smallInlineMaxUses
              && not (hasLetRec val)
              && exprSizeCap Budget.smallInlineMaxNodes val < Budget.smallInlineMaxNodes
              && allUsesAreCalls lvl (freeLevels val) body
      in
        if canInline then
          let
            Tuple n1 subbed = replaceWithFreshDirect root lvl val n0 body
          in
            Just (simplifyExprVal env root (fuel - 1) n1 subbed)
        else
          Nothing

replaceWithFreshDirect
  :: NeutralExpr -> Level -> NeutralExpr -> Int -> NeutralExpr -> Tuple Int NeutralExpr
replaceWithFreshDirect root target replacement n0 expr =
  case go n0 expr of
    Nothing -> Tuple n0 expr
    Just res -> res
  where
  go n (NeutralExpr syntax) = case syntax of
    Local _ l | l == target ->
      Just (freshenBindersDirect (ensureNextLvl root n) replacement)
    other -> stateNonShadowedOpt target go n other

isPureVal :: SimplifyEnv -> NeutralExpr -> Boolean
isPureVal env expr = go expr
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
