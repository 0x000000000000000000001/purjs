-- | Analysis and static-argument predicates for self-recursive worker-wrapper
-- | specialization (`Purjs.TastPass.StaticSpec.RecSpec`), supporting both
-- | curried (`Abs`/`App`) and uncurried (`UncurriedAbs`/`UncurriedApp`)
-- | functions across same-module and cross-module boundaries.
module Purjs.TastPass.StaticSpec.RecAnalysis
  ( RecCandidate
  , analyzeRec
  , cacheKey
  , isPrimOrdApp
  , isPurePrimVar
  , isRecSpecArg
  ) where

import Prelude

import Data.Array as A
import Data.Foldable (all, any)
import Data.Maybe (Maybe(..))
import Data.Newtype (unwrap)
import Data.Set as Set
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Purjs.Budget as Budget
import Purjs.TastPass.Common.NeutralExpr (bounded, collectFlatApps, local, peel)
import Purjs.TastPass.Common.Scope (freeLevels)
import Purjs.TastPass.StaticSpec.AlphaKey (alphaExprKey)
import Purjs.TastPass.StaticSpec.Support
  ( ParamStage(..)
  , StagedFn
  , StaticDicts
  , hasEffects
  , hasLetRec
  , isStaticDictRef
  , peelStagedFn
  )
import PureScript.Backend.Optimizer.CoreFn (Ident(..), Literal(..), ModuleName(..), Qualified(..))
import PureScript.Backend.Optimizer.Semantics (NeutralExpr(..))
import PureScript.Backend.Optimizer.Syntax (BackendAccessor(..), BackendSyntax(..))

type RecCandidate =
  { originMod :: ModuleName
  , ident :: Ident
  , fn :: StagedFn
  , invariantIndices :: Array Int
  , isUncurried :: Boolean
  }

analyzeRec :: Int -> ModuleName -> Ident -> NeutralExpr -> Maybe RecCandidate
analyzeRec nodeLimit originMod ident expr =
  if not (bounded nodeLimit expr) || hasEffects expr || hasLetRec expr then Nothing
  else
    let
      Tuple isUncurried fn = case peel expr of
        UncurriedAbs ps body -> Tuple true { stages: [ StageAbs ps ], params: ps, body }
        _ -> Tuple false (peelStagedFn expr)
      k = A.length fn.params
      validShape = true
    in
      if not validShape || k < 2 || k > Budget.letRecLiftMaxParams then Nothing
      else if any (stageMentionsVar originMod ident) fn.stages then Nothing
      else case collectSelfCalls isUncurried originMod ident k fn.body of
        Nothing -> Nothing
        Just calls
          | A.null calls -> Nothing
          | otherwise ->
              let
                inv = A.mapMaybe identity $
                  A.mapWithIndex (checkInvariant calls) fn.params
              in
                if A.null inv then Nothing
                else Just { originMod, ident, fn, invariantIndices: inv, isUncurried }
  where
  checkInvariant calls idx (Tuple _ lvl) =
    if all (\callArgs -> maybeFalse (local lvl) (A.index callArgs idx)) calls then Just idx
    else Nothing

  maybeFalse p = case _ of
    Just x -> p x
    Nothing -> false

stageMentionsVar :: ModuleName -> Ident -> ParamStage -> Boolean
stageMentionsVar modName ident = case _ of
  StageAbs _ -> false
  StageLet _ val -> mentionsVar modName ident val

mentionsVar :: ModuleName -> Ident -> NeutralExpr -> Boolean
mentionsVar modName ident (NeutralExpr syntax) = case syntax of
  Var (Qualified (Just m) i) -> m == modName && i == ident
  other -> any (mentionsVar modName ident) other

collectSelfCalls
  :: Boolean -> ModuleName -> Ident -> Int -> NeutralExpr -> Maybe (Array (Array NeutralExpr))
collectSelfCalls isUncurried modName ident arity = go
  where
  go expr@(NeutralExpr syntax) = case syntax of
    Var (Qualified (Just m) i) | m == modName && i == ident -> Nothing
    UncurriedApp head args | isUncurried ->
      case peel head of
        Var (Qualified (Just m) i) | m == modName && i == ident ->
          if A.length args /= arity then Nothing
          else do
            nested <- A.concat <$> traverse go args
            Just (A.cons args nested)
        _ -> do
          hCalls <- go head
          aCalls <- A.concat <$> traverse go args
          Just (hCalls <> aCalls)
    App _ _ | not isUncurried ->
      let
        Tuple head args = collectFlatApps expr
      in
        case peel head of
          Var (Qualified (Just m) i) | m == modName && i == ident ->
            if A.length args < arity then Nothing
            else do
              nested <- A.concat <$> traverse go args
              Just (A.cons args nested)
          _ -> do
            hCalls <- go head
            aCalls <- A.concat <$> traverse go args
            Just (hCalls <> aCalls)
    other -> A.concat <$> traverse go (A.fromFoldable other)

cacheKey :: Qualified Ident -> Array (Tuple Int NeutralExpr) -> Maybe String
cacheKey (Qualified mbMod fIdent) pairs =
  let
    modPrefix = case mbMod of
      Just m -> unwrap m <> "."
      Nothing -> ""
    part (Tuple idx arg) = case peel arg of
      Var (Qualified (Just m) d) ->
        Just (show idx <> ":" <> unwrap m <> "." <> unwrap d)
      Accessor target (GetProp p) | Var (Qualified (Just m) d) <- peel target ->
        Just (show idx <> ":" <> unwrap m <> "." <> unwrap d <> "." <> p)
      _ | Just ordName <- matchPrimOrdApp arg ->
        Just (show idx <> ":ord:" <> ordName)
      _ | Set.isEmpty (freeLevels arg) && bounded Budget.inputNodes arg ->
        map (\k -> show idx <> ":expr:" <> k) (alphaExprKey arg)
      _ -> Nothing
  in
    map (\ps -> modPrefix <> unwrap fIdent <> "|" <> A.intercalate "," ps) (traverse part pairs)

isRecSpecArg :: StaticDicts -> NeutralExpr -> Boolean
isRecSpecArg dicts expr =
  isStaticDictRef dicts expr
    || isStaticDictField dicts expr
    || isPrimOrdApp expr
    || isPurePrimVar expr
    ||
      ( Set.isEmpty (freeLevels expr)
          && bounded Budget.inputNodes expr
          && not (hasEffects expr)
          && not (hasLetRec expr)
          && case peel expr of
            Lit (LitRecord _) -> true
            Abs _ _ -> true
            UncurriedAbs _ _ -> true
            _ -> false
      )

isPrimOrdApp :: NeutralExpr -> Boolean
isPrimOrdApp expr = case matchPrimOrdApp expr of
  Just _ -> true
  Nothing -> false

matchPrimOrdApp :: NeutralExpr -> Maybe String
matchPrimOrdApp expr = case peel expr of
  App _ _ ->
    let
      Tuple head args = collectFlatApps expr
    in
      case peel head, args of
        Var (Qualified (Just (ModuleName "Data.Ord")) (Ident fn)), [ a, b, c ]
          | isPrimOrdImplName fn
          , Set.isEmpty (freeLevels a) && Set.isEmpty (freeLevels b) && Set.isEmpty (freeLevels c)
          , bounded 8 a && bounded 8 b && bounded 8 c ->
              Just fn
        _, _ -> Nothing
  _ -> Nothing

isPrimOrdImplName :: String -> Boolean
isPrimOrdImplName = case _ of
  "ordIntImpl" -> true
  "ordNumberImpl" -> true
  "ordStringImpl" -> true
  "ordCharImpl" -> true
  "ordBooleanImpl" -> true
  _ -> false

isStaticDictField :: StaticDicts -> NeutralExpr -> Boolean
isStaticDictField dicts expr = case peel expr of
  Accessor target (GetProp _) -> isStaticDictRef dicts target
  _ -> false

isPurePrimVar :: NeutralExpr -> Boolean
isPurePrimVar expr = case peel expr of
  Var (Qualified (Just (ModuleName mn)) (Ident fn)) -> case mn, fn of
    "Data.Function", "const" -> true
    "Data.Semiring", "intAdd" -> true
    "Data.Semiring", "intMul" -> true
    "Data.Semiring", "numAdd" -> true
    "Data.Semiring", "numMul" -> true
    "Data.Ring", "intSub" -> true
    "Data.Ring", "numSub" -> true
    "Data.Semigroup", "concatString" -> true
    _, _ -> false
  _ -> false
