-- | Lift trailing 1-arg lambdas out of pure `Branch`/`Let` trees on top-level
-- | bindings (e.g. `StateT` / `ReaderT` / `ExceptT` functions whose arms return
-- | `\s -> ...`), exposing true function arity for uncurrying, partial-app
-- | fusion, and `Either` return unboxing.
module Purjs.TastPass.Simplify.EtaLift
  ( canEtaLift
  , etaLiftGroups
  ) where

import Prelude

import Data.Array.NonEmpty as NEA
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Tuple (Tuple(..))
import Purjs.Budget as Budget
import Purjs.TastPass.Common.NeutralExpr (bounded, peel)
import Purjs.TastPass.Common.Scope (maxLevel, replaceLevelWithExpr)
import Purjs.TastPass.Common.ScopeWalk (syntaxAny)
import Purjs.TastPass.StaticSpec.Support (hasEffects, hasLetRec)
import PureScript.Backend.Optimizer.Convert (BackendBindingGroup)
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))
import PureScript.Backend.Optimizer.Semantics (NeutralExpr(..))
import PureScript.Backend.Optimizer.Syntax (BackendSyntax(..), Level(..), Pair(..))

-- | Fast O(spine) check used by `moduleNeedsPreSimplify`.
canEtaLift :: NeutralExpr -> Boolean
canEtaLift expr = case peelNestedAbs expr of
  Just { body } -> isLiftableBody body
  Nothing -> false

peelNestedAbs
  :: NeutralExpr
  -> Maybe { params :: NEA.NonEmptyArray (Tuple (Maybe Ident) Level), body :: NeutralExpr }
peelNestedAbs expr = case peel expr of
  Abs ps inner -> Just (go ps inner)
  _ -> Nothing
  where
  go acc cur = case peel cur of
    Abs ps2 inner2 -> go (acc <> ps2) inner2
    _ -> { params: acc, body: cur }

etaLiftGroups
  :: forall a
   . Array (BackendBindingGroup a NeutralExpr)
  -> Array (BackendBindingGroup a NeutralExpr)
etaLiftGroups groups = map
  ( \g -> g
      { bindings = map
          ( \(Tuple ident expr) -> Tuple ident (fromMaybe expr (etaLiftBranchAbsOpt expr))
          )
          g.bindings
      }
  )
  groups

etaLiftBranchAbsOpt :: NeutralExpr -> Maybe NeutralExpr
etaLiftBranchAbsOpt root = case peelNestedAbs root of
  Just { params, body }
    | isLiftableBody body
    , bounded Budget.scanNodes root ->
        let
          nextLvl = maxLevel root + 1
          sLvl = Level nextLvl
          liftedBody = stripLeadingParam sLvl body
          lifted1 = NeutralExpr (Abs (NEA.snoc params (Tuple (Just (Ident "$st")) sLvl)) liftedBody)
        in
          Just (go 1 (nextLvl + 1) lifted1)
  _ -> Nothing
  where
  go remaining nextLvl expr
    | remaining <= 0 = expr
    | otherwise = case peelNestedAbs expr of
        Just { params, body } | isLiftableBody body ->
          let
            sLvl = Level nextLvl
            liftedBody = stripLeadingParam sLvl body
          in
            go (remaining - 1) (nextLvl + 1)
              (NeutralExpr (Abs (NEA.snoc params (Tuple (Just (Ident "$st")) sLvl)) liftedBody))
        _ -> expr

isLiftableBody :: NeutralExpr -> Boolean
isLiftableBody body =
  let
    st = checkBody body
  in
    st.ok && st.hasBranch && st.absCount >= 1
  where
  checkBody expr = case peel expr of
    Branch pairs def ->
      let
        init = NEA.foldl1 combine (map (\(Pair _ b) -> checkLeaf b) pairs)
        res = combine init (checkLeaf def)
      in
        res { hasBranch = true }
    Let _ _ val inner | isCheapPure val -> checkBody inner
    _ -> { ok: false, hasBranch: false, absCount: 0 }

  checkLeaf expr = case peel expr of
    Fail _ -> { ok: true, hasBranch: false, absCount: 0 }
    Abs _ _ -> { ok: true, hasBranch: false, absCount: 1 }
    Let _ _ val inner | isCheapPure val -> checkLeaf inner
    Branch pairs def ->
      let
        init = NEA.foldl1 combine (map (\(Pair _ b) -> checkLeaf b) pairs)
      in
        (combine init (checkLeaf def)) { hasBranch = true }
    other | isCheapPure (NeutralExpr other) -> { ok: true, hasBranch: false, absCount: 0 }
    _ -> { ok: false, hasBranch: false, absCount: 0 }

  combine a b =
    { ok: a.ok && b.ok
    , hasBranch: a.hasBranch || b.hasBranch
    , absCount: a.absCount + b.absCount
    }

  isCheapPure val =
    bounded 48 val && not (hasEffects val) && not (hasLetRec val) && not (hasPartialCrash val)

hasPartialCrash :: NeutralExpr -> Boolean
hasPartialCrash (NeutralExpr syn) = case syn of
  Var (Qualified (Just (ModuleName mn)) _) ->
    mn == "Partial" || mn == "Partial.Unsafe" || mn == "Effect.Exception"
  other -> syntaxAny hasPartialCrash other

stripLeadingParam :: Level -> NeutralExpr -> NeutralExpr
stripLeadingParam sLvl expr = case peel expr of
  Fail msg -> NeutralExpr (Fail msg)
  Abs ps inner ->
    let
      { head: Tuple _ oldLvl, tail } = NEA.uncons ps
      inner' = replaceLevelWithExpr oldLvl (NeutralExpr (Local (Just (Ident "$st")) sLvl)) inner
    in
      case NEA.fromArray tail of
        Nothing -> inner'
        Just rest -> NeutralExpr (Abs rest inner')
  Let id l val inner ->
    NeutralExpr (Let id l val (stripLeadingParam sLvl inner))
  Branch pairs def ->
    NeutralExpr
      ( Branch
          (map (\(Pair c b) -> Pair c (stripLeadingParam sLvl b)) pairs)
          (stripLeadingParam sLvl def)
      )
  App fn args ->
    NeutralExpr (App fn (NEA.snoc args (NeutralExpr (Local (Just (Ident "$st")) sLvl))))
  _ ->
    NeutralExpr (App expr (NEA.singleton (NeutralExpr (Local (Just (Ident "$st")) sLvl))))
