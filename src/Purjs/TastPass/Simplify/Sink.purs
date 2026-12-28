-- | Dead-branch pure `Let` sinking on `NeutralExpr`.
-- | Moves pure, effect-free, crash-free `Let ident lvl val` bindings into the
-- | sole arm of an immediately following `Branch` (or `EffectBind _ _ (Branch ...)`
-- | when unused after the branch) so cold `where`/local bindings (such as conflict
-- | resolution tables or guarded string slices) are never computed on the hot path.
module Purjs.TastPass.Simplify.Sink
  ( trySinkLetIntoBranch
  , hasSinkCandidate
  ) where

import Prelude

import Data.Array.NonEmpty as NEA
import Data.Foldable (any, foldl)
import Data.Maybe (Maybe(..))
import Purjs.TastPass.Common.NeutralExpr (peel)
import Purjs.TastPass.Common.Scope (hasFreeLevel)
import Purjs.TastPass.StaticSpec.Support (hasEffects)
import PureScript.Backend.Optimizer.CoreFn (Ident, ModuleName(..), Qualified(..))
import PureScript.Backend.Optimizer.Semantics (NeutralExpr(..))
import PureScript.Backend.Optimizer.Syntax (BackendSyntax(..), Level, Pair(..))

trySinkLetIntoBranch
  :: Maybe Ident -> Level -> NeutralExpr -> NeutralExpr -> Maybe NeutralExpr
trySinkLetIntoBranch ident lvl val body
  | not (isSinkSafeVal val) = Nothing
  | otherwise = case peel body of
      Branch pairs def ->
        sinkIntoBranch ident lvl val pairs def
      EffectBind bId bLvl (NeutralExpr (Branch pairs def)) next
        | bLvl /= lvl
        , not (hasFreeLevel lvl next) ->
            map (\br -> NeutralExpr (EffectBind bId bLvl br next))
              (sinkIntoBranch ident lvl val pairs def)
      _ -> Nothing

sinkIntoBranch
  :: Maybe Ident
  -> Level
  -> NeutralExpr
  -> NEA.NonEmptyArray (Pair NeutralExpr)
  -> NeutralExpr
  -> Maybe NeutralExpr
sinkIntoBranch ident lvl val pairs def =
  let
    pArr = NEA.toArray pairs
    inConds = any (\(Pair c _) -> hasFreeLevel lvl c) pArr
  in
    if inConds then Nothing
    else
      let
        armUses = map (\(Pair _ b) -> hasFreeLevel lvl b) pArr
        defUses = hasFreeLevel lvl def
        totalUses = foldl (\n u -> if u then n + 1 else n) (if defUses then 1 else 0) armUses
      in
        if totalUses /= 1 then Nothing
        else if defUses then
          Just (NeutralExpr (Branch pairs (NeutralExpr (Let ident lvl val def))))
        else
          let
            pairs' = map
              ( \(Pair c b) ->
                  if hasFreeLevel lvl b then Pair c (NeutralExpr (Let ident lvl val b))
                  else Pair c b
              )
              pairs
          in
            Just (NeutralExpr (Branch pairs' def))

isSinkSafeVal :: NeutralExpr -> Boolean
isSinkSafeVal val = not (hasEffects val) && not (hasUnsafeOrFail val) && not (isTrivial val)

isTrivial :: NeutralExpr -> Boolean
isTrivial e = case peel e of
  Local _ _ -> true
  Var _ -> true
  Lit _ -> true
  PrimUndefined -> true
  _ -> false

hasUnsafeOrFail :: NeutralExpr -> Boolean
hasUnsafeOrFail (NeutralExpr syn) = case syn of
  Fail _ -> true
  Var (Qualified (Just (ModuleName mn)) _)
    | mn == "Effect.Unsafe" || mn == "Partial.Unsafe" || mn == "Debug" -> true
  other -> any hasUnsafeOrFail other

hasSinkCandidate :: NeutralExpr -> Boolean
hasSinkCandidate (NeutralExpr syn) = case syn of
  Let _ _ _ (NeutralExpr (Branch _ _)) -> true
  Let _ _ _ (NeutralExpr (EffectBind _ _ (NeutralExpr (Branch _ _)) _)) -> true
  other -> any hasSinkCandidate other
