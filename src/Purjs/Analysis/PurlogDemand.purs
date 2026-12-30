-- | Whole-program Release declaration reachability and export-demand pruning
-- | for `purjs`, powered by the target-independent `Purlog.Demand` solver.
-- |
-- | Runs only in Release mode with an explicit `--main <Module>` (never in `--dev`).
module Purjs.Analysis.PurlogDemand
  ( module ReExport
  , isPurlogDisabledEnv
  , computeJsDemand
  , computeJsDemandForRoots
  , demandHashForModule
  , isModuleReachable
  , pruneModuleWithDemand
  , applyDemandToModules
  , applyDemandToDigests
  , formatDemandStats
  ) where

import Prelude

import Data.Array as Array
import Data.Foldable (foldl)
import Data.FunctorWithIndex (mapWithIndex)
import Data.List (List)
import Data.List as List
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Newtype (unwrap)
import Data.Set (Set)
import Data.Set as Set
import Data.String as String
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Node.Process as Process
import Purjs.Analysis.PurlogDemand.Facts (extractModuleFacts) as ReExport
import Purjs.Analysis.PurlogDemand.Facts
  ( conditionalCodegenTargets
  , conditionalStdlibHelpers
  , extractModuleFacts
  , intrinsicWholeOnReachMods
  , scanJsFfiTargetMods
  )
import Purjs.Build.CacheBin (sha256Utf8)
import PureScript.Backend.Optimizer.CoreFn
  ( Ann
  , Bind(..)
  , Binding(..)
  , Expr(..)
  , Ident(..)
  , Module(..)
  , ModuleName(..)
  , ReExport(..)
  , importName
  )
import Purlog.Demand
  ( DeclRef
  , DemandResult
  , ModuleFacts
  , defaultPolicy
  , emptyDemand
  , solveDemand
  )

-- | Kill-switch env var `PURJS_NO_PURLOG=1` (or `true`) disables `Purlog.Demand`
-- | so the exact same compiled binary can be benchmarked A/B.
isPurlogDisabledEnv :: Effect Boolean
isPurlogDisabledEnv = do
  mbVal <- Process.lookupEnv "PURJS_NO_PURLOG"
  pure case mbVal of
    Nothing -> false
    Just raw ->
      let
        v = String.toLower (String.trim raw)
      in
        v == "1" || v == "true"

computeJsDemand
  :: Maybe String
  -> Array (Module Ann)
  -> Map String ModuleFacts
  -> Map ModuleName String
  -> DemandResult
computeJsDemand mbMain mods precomputedFacts foreignSources = case mbMain of
  Nothing -> emptyDemand
  Just mainMod -> computeJsDemandForRoots [ mainMod ] mods precomputedFacts foreignSources

computeJsDemandForRoots
  :: Array String
  -> Array (Module Ann)
  -> Map String ModuleFacts
  -> Map ModuleName String
  -> DemandResult
computeJsDemandForRoots rawRoots mods precomputedFacts foreignSources =
  case Array.uncons (Array.nub rawRoots) of
    Nothing -> emptyDemand
    Just { head: primaryRoot, tail: otherRoots } ->
      let
        facts = map
          ( \mod@(Module m) ->
              fromMaybe (extractModuleFacts mod) (Map.lookup (unwrap m.name) precomputedFacts)
          )
          mods
        factsByName = Map.fromFoldable (map (\f -> Tuple f.name f) facts)
        knownMods = Set.fromFoldable (map _.name facts)
        ffiTargets = Array.concatMap
          ( \(Tuple (ModuleName nm) src) ->
              if not (Set.member nm knownMods) then []
              else map (\toMod -> { fromMod: nm, toMod }) (scanJsFfiTargetMods knownMods nm src)
          )
          (Map.toUnfoldable foreignSources :: Array (Tuple ModuleName String))
        codegenTargets = Array.filter
          (\e -> Set.member e.fromMod knownMods && Set.member e.toMod knownMods)
          conditionalCodegenTargets
        extraSeeds = foldl
          ( \acc nm -> case Map.lookup nm factsByName of
              Nothing -> acc
              Just f ->
                if Map.member "main" f.declRefs || Array.elem "main" f.foreignNames then
                  acc { decls = Array.snoc acc.decls { mod: nm, ident: "main" } }
                else
                  acc { whole = Array.snoc acc.whole nm }
          )
          { decls: [], whole: [] }
          otherRoots
        policy = (defaultPolicy primaryRoot)
          { extraRootDecls = extraSeeds.decls
          , rootWholeMods = extraSeeds.whole
          , wholeOnReachMods = intrinsicWholeOnReachMods
          , modWholeTargets = ffiTargets <> codegenTargets
          , modHelperRefs = buildConditionalHelpers facts <> buildSpecDiscoveryHelpers knownMods
              facts
          }
      in
        solveDemand policy facts

buildConditionalHelpers
  :: Array ModuleFacts -> Array { fromMod :: String, target :: DeclRef }
buildConditionalHelpers = Array.concatMap \f ->
  case Map.lookup f.name conditionalStdlibHelpers of
    Nothing -> []
    Just hs -> Array.mapMaybe
      ( \h ->
          if Map.member h f.declRefs || Array.elem h f.foreignNames then
            Just { fromMod: f.name, target: { mod: f.name, ident: h } }
          else Nothing
      )
      hs

buildSpecDiscoveryHelpers
  :: Set String -> Array ModuleFacts -> Array { fromMod :: String, target :: DeclRef }
buildSpecDiscoveryHelpers knownMods facts =
  if not (Set.member "Test.Spec.Discovery" knownMods) then []
  else Array.mapMaybe
    ( \f ->
        if f.name /= "Test.Spec.Discovery" && Array.elem "spec" f.exports then
          Just { fromMod: "Test.Spec.Discovery", target: { mod: f.name, ident: "spec" } }
        else Nothing
    )
    facts

demandHashForModule :: DemandResult -> String -> String
demandHashForModule demand modName =
  if not demand.enabled then "ALL"
  else if Set.member modName demand.wholeReachableMods then "WHOLE"
  else
    let
      live = Array.sort
        (Array.fromFoldable (fromMaybe Set.empty (Map.lookup modName demand.reachableDeclsByMod)))
      ext = Array.sort
        (Array.fromFoldable (fromMaybe Set.empty (Map.lookup modName demand.extDemandedByMod)))
    in
      if Array.null live && Array.null ext then "EMPTY"
      else sha256Utf8 (String.joinWith "," live <> "\x00" <> String.joinWith "," ext)

isModuleNameReachable :: DemandResult -> String -> Boolean
isModuleNameReachable demand dotted =
  if not demand.enabled then true
  else Set.member dotted demand.wholeReachableMods || Map.member dotted demand.reachableDeclsByMod

isModuleReachable :: DemandResult -> Module Ann -> Boolean
isModuleReachable demand (Module m) = isModuleNameReachable demand (unwrap m.name)

isCtorExpr :: Expr Ann -> Boolean
isCtorExpr = case _ of
  ExprConstructor _ _ _ _ -> true
  ExprTypeApp _ inner _ -> isCtorExpr inner
  _ -> false

collectCtorNames :: Array (Bind Ann) -> Set String
collectCtorNames = foldl step Set.empty
  where
  step acc = case _ of
    NonRec (Binding _ (Ident nm) e) -> if isCtorExpr e then Set.insert nm acc else acc
    Rec bs -> foldl (\a (Binding _ (Ident nm) e) -> if isCtorExpr e then Set.insert nm a else a)
      acc
      bs

pruneModuleWithDemand :: DemandResult -> Module Ann -> Module Ann
pruneModuleWithDemand demand mod@(Module m) =
  if not demand.enabled then mod
  else
    let
      dotted = unwrap m.name
      prunedImports =
        Array.filter (\imp -> isModuleNameReachable demand (unwrap (importName imp))) m.imports
    in
      if Set.member dotted demand.wholeReachableMods then
        Module
          ( m
              { imports = prunedImports
              , reExports =
                  Array.filter (\(ReExport (ModuleName rm) _) -> isModuleNameReachable demand rm)
                    m.reExports
              }
          )
      else
        let
          liveSet = fromMaybe Set.empty (Map.lookup dotted demand.reachableDeclsByMod)
          extSet = fromMaybe Set.empty (Map.lookup dotted demand.extDemandedByMod)
          ctorNames = collectCtorNames m.decls
          keepBinding (Binding _ (Ident nm) e) = Set.member nm liveSet || isCtorExpr e
          prunedDecls = Array.mapMaybe (pruneBind keepBinding) m.decls
          prunedExports = Array.filter
            ( \id_@(Ident nm) ->
                Set.member nm extSet || Map.member id_ m.foreign || Set.member nm ctorNames
            )
            m.exports
          prunedReExports = Array.filter
            ( \(ReExport (ModuleName reMod) (Ident reIdent)) ->
                Set.member reIdent extSet && isModuleNameReachable demand reMod
            )
            m.reExports
        in
          Module
            ( m
                { imports = prunedImports
                , decls = prunedDecls
                , exports = prunedExports
                , reExports = prunedReExports
                }
            )

pruneBind :: (Binding Ann -> Boolean) -> Bind Ann -> Maybe (Bind Ann)
pruneBind keep = case _ of
  NonRec b -> if keep b then Just (NonRec b) else Nothing
  Rec bs ->
    let
      kept = Array.filter keep bs
    in
      if Array.null kept then Nothing else Just (Rec kept)

applyDemandToModules :: DemandResult -> List (Module Ann) -> List (Module Ann)
applyDemandToModules demand mods =
  if not demand.enabled then mods
  else map (pruneModuleWithDemand demand) (List.filter (isModuleReachable demand) mods)

applyDemandToDigests :: DemandResult -> Map String String -> Map String String
applyDemandToDigests demand digests =
  if not demand.enabled then digests
  else mapWithIndex (\name dig -> dig <> ":pl:" <> demandHashForModule demand name) digests

formatDemandStats :: DemandResult -> String
formatDemandStats demand =
  let
    st = demand.stats
  in
    "[purjs] purlog demand: live=" <> show st.liveDecls <> "/" <> show st.totalDecls
      <> " dead="
      <> show st.deadDecls
      <> " ext="
      <> show st.liveExtDemanded
      <> " wholeMods="
      <> show st.wholeMods
