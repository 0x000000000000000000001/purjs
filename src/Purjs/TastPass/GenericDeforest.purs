-- | General deforestation of `Data.Generic.Rep` typeclass derivations
-- | (`Data.Eq.Generic.genericEq`, `Data.Ord.Generic.genericCompare`,
-- | `Data.Show.Generic.genericShow`).
-- |
-- | When applied to a statically known `Generic` dictionary `{ to, from }`
-- | (where `from` maps ADT constructors via `OpIsTag` / direct field projections
-- | into `Inl` / `Inr` / `Product` / `NoArguments` trees) and a finite static
-- | `generic{Eq,Ord,Show}{Sum,Constructor,Product,Argument,NoArguments}`
-- | dictionary tree, this pass compiles the operation directly into native
-- | `OpIsTag` branch dispatch and direct field comparisons/formatting in linear
-- | time, with zero intermediate `Inl`/`Inr`/`Product` allocations and zero
-- | sum-tree closure dispatch.
module Purjs.TastPass.GenericDeforest (optimize) where

import Prelude

import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Foldable (foldl)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Tuple (Tuple(..))
import Purjs.Budget as Budget
import Purjs.TastPass.Common.NeutralExpr (appSpineHead, collectFlatApps, peel)
import Purjs.TastPass.Common.ScopeWalk (mapNeaOpt, mapSyntaxOpt, syntaxAny)
import Purjs.TastPass.GenericDeforest.Eq (tryDeforestEq)
import Purjs.TastPass.GenericDeforest.Ord (tryDeforestOrd)
import Purjs.TastPass.GenericDeforest.Parse (parseGenericDict, resolveGeneric)
import Purjs.TastPass.GenericDeforest.Show (tryDeforestShow)
import Purjs.TastPass.GenericDeforest.Support (Env)
import PureScript.Backend.Optimizer.Convert (BackendModule)
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))
import PureScript.Backend.Optimizer.Semantics (NeutralExpr(..))
import PureScript.Backend.Optimizer.Syntax (BackendSyntax(..))

isGenericOpVar :: Qualified Ident -> Boolean
isGenericOpVar = case _ of
  Qualified (Just (ModuleName "Data.Eq.Generic")) (Ident "genericEq") -> true
  Qualified (Just (ModuleName "Data.Ord.Generic")) (Ident "genericCompare") -> true
  Qualified (Just (ModuleName "Data.Show.Generic")) (Ident "genericShow") -> true
  _ -> false

exprHasGenericOp :: NeutralExpr -> Boolean
exprHasGenericOp (NeutralExpr syntax) = case syntax of
  Var q -> isGenericOpVar q
  other -> syntaxAny exprHasGenericOp other

optimize :: BackendModule -> BackendModule
optimize mod =
  let
    allBindings = A.concatMap _.bindings mod.bindings
    genericMap = Map.fromFoldable
      ( A.mapMaybe
          (\(Tuple ident expr) -> Tuple ident <$> parseGenericDict expr)
          allBindings
      )
  in
    if Map.isEmpty genericMap then mod
    else if not (A.any (\(Tuple _ e) -> exprHasGenericOp e) allBindings) then mod
    else
      let
        topBindings = Map.fromFoldable allBindings

        env0 :: Env
        env0 = { modName: mod.name, topBindings, genericMap, locals: Map.empty }
        rewriteBind (Tuple ident expr) =
          if not (exprHasGenericOp expr) then Tuple ident expr
          else Tuple ident (fromMaybe expr (rewriteExprOpt env0 expr))
      in
        mod
          { bindings = map
              (\g -> g { bindings = map rewriteBind g.bindings })
              mod.bindings
          }

-- | Sharing-preserving rewrite of `genericEq` / `genericCompare` / `genericShow`
-- | applications while tracking local `Let` bindings so CSE'd dict trees resolve.
rewriteExprOpt :: Env -> NeutralExpr -> Maybe NeutralExpr
rewriteExprOpt env expr@(NeutralExpr syntax) = case syntax of
  Let mbId lvl val body ->
    let
      mv = rewriteExprOpt env val
      val' = fromMaybe val mv
      env' = env { locals = Map.insert lvl val' env.locals }
      mb = rewriteExprOpt env' body
    in
      case mv, mb of
        Nothing, Nothing -> Nothing
        _, _ -> Just (NeutralExpr (Let mbId lvl val' (fromMaybe body mb)))
  EffectBind mbId lvl val body ->
    let
      mv = rewriteExprOpt env val
      env' = env { locals = Map.delete lvl env.locals }
      mb = rewriteExprOpt env' body
    in
      case mv, mb of
        Nothing, Nothing -> Nothing
        _, _ -> Just (NeutralExpr (EffectBind mbId lvl (fromMaybe val mv) (fromMaybe body mb)))
  Abs params body ->
    let
      env' = env
        { locals = foldl (\m (Tuple _ l) -> Map.delete l m) env.locals (NEA.toArray params) }
    in
      map (\b' -> NeutralExpr (Abs params b')) (rewriteExprOpt env' body)
  UncurriedAbs params body ->
    let
      env' = env { locals = foldl (\m (Tuple _ l) -> Map.delete l m) env.locals params }
    in
      map (\b' -> NeutralExpr (UncurriedAbs params b')) (rewriteExprOpt env' body)
  UncurriedEffectAbs params body ->
    let
      env' = env { locals = foldl (\m (Tuple _ l) -> Map.delete l m) env.locals params }
    in
      map (\b' -> NeutralExpr (UncurriedEffectAbs params b')) (rewriteExprOpt env' body)
  LetRec lvl binds body ->
    let
      env' = env { locals = Map.delete lvl env.locals }
      mbs = mapNeaOpt (\(Tuple id v) -> map (Tuple id) (rewriteExprOpt env' v)) binds
      mb = rewriteExprOpt env' body
    in
      case mbs, mb of
        Nothing, Nothing -> Nothing
        _, _ -> Just (NeutralExpr (LetRec lvl (fromMaybe binds mbs) (fromMaybe body mb)))
  App _ _ ->
    case tryDeforestGeneric env expr of
      Just deforested ->
        Just
          ( if exprHasGenericOp deforested then fromMaybe deforested (rewriteExprOpt env deforested)
            else deforested
          )
      Nothing -> map NeutralExpr (mapSyntaxOpt (rewriteExprOpt env) syntax)
  _ -> map NeutralExpr (mapSyntaxOpt (rewriteExprOpt env) syntax)

tryDeforestGeneric :: Env -> NeutralExpr -> Maybe NeutralExpr
tryDeforestGeneric env expr = case peel (appSpineHead expr) of
  Var q | isGenericOpVar q ->
    let
      Tuple head allArgs = collectFlatApps expr
    in
      case peel head of
        Var (Qualified (Just (ModuleName "Data.Eq.Generic")) (Ident "genericEq"))
          | A.length allArgs >= 2
          , [ genArg, dictArg ] <- A.take 2 allArgs -> do
              shape <- resolveGeneric env genArg
              tryDeforestEq Budget.genericMaxDepth env expr shape dictArg (A.drop 2 allArgs)
        Var (Qualified (Just (ModuleName "Data.Ord.Generic")) (Ident "genericCompare"))
          | A.length allArgs >= 2
          , [ genArg, dictArg ] <- A.take 2 allArgs -> do
              shape <- resolveGeneric env genArg
              tryDeforestOrd Budget.genericMaxDepth env expr shape dictArg (A.drop 2 allArgs)
        Var (Qualified (Just (ModuleName "Data.Show.Generic")) (Ident "genericShow"))
          | A.length allArgs >= 2
          , [ genArg, dictArg ] <- A.take 2 allArgs -> do
              shape <- resolveGeneric env genArg
              tryDeforestShow Budget.genericMaxDepth env expr shape dictArg (A.drop 2 allArgs)
        _ -> Nothing
  _ -> Nothing
