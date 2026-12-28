-- | Shared source discovery, fast-scope caching, diagnostic reporting, and
-- | foreign-reference reachability helpers for `Purjs.Frontend`.
module Purjs.Frontend.Scope
  ( module ReExport
  , DaemonWarmState
  , FrontendConfig
  , ScopePaths
  , buildScopePaths
  , baseCompileOptions
  , compileWithFastScopeEffect
  , discoverSourcesEffect
  , reportCompileResultEffect
  , selectModuleEntries
  , syncFastScopeEffect
  , reachableNamesWithForeign
  , hasMissingForeignTargets
  , anyFileHasForeignRefs
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl, for_)
import Data.List (List(..))
import Data.List as List
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Set (Set)
import Data.Set as Set
import Data.String as String
import Data.String.Pattern (Pattern(..))
import Effect (Effect)
import Mu.Api as Mu
import Purjs.Foreign.JsFiles
  ( ForeignScanCache
  , readForeignModuleRefsBatch
  , readForeignModuleRefsBatchCached
  )
import Purjs.Frontend.MuHost as Host
import Purjs.Frontend.Path (dedupPreserve)
import Purjs.Frontend.SpagoSources (SpagoProject) as ReExport
import Purjs.Frontend.SpagoSources (SpagoProject, discoverSpagoProject)

type DaemonWarmState =
  { muCache :: Maybe Mu.WarmMuCache
  , project :: Maybe SpagoProject
  }

type FrontendConfig =
  { workspaceDir :: String
  , spagoMode :: Boolean
  , spagoTest :: Boolean
  , spagoPackage :: Maybe String
  , sources :: Array String
  , outputDir :: String
  , emitTcorefn :: Boolean
  , forceBuild :: Boolean
  , noCache :: Boolean
  , jsonErrors :: Boolean
  , censorCodes :: Array String
  , strictWarnings :: Boolean
  , mainModule :: Maybe String
  , pruneToMain :: Boolean
  , quiet :: Boolean
  , verbose :: Boolean
  , foreignCache :: Maybe ForeignScanCache
  , onModuleCompiled :: Maybe (Mu.CompiledModuleMem -> String)
  , warmCache :: Maybe Mu.WarmMuCache
  , cachedProject :: Maybe SpagoProject
  }

type ScopePaths =
  { mainRoot :: String
  , scopeKey :: String
  , scopePath :: String
  , fastScopePath :: String
  , pkgNameStr :: String
  }

buildScopePaths :: FrontendConfig -> ScopePaths
buildScopePaths config =
  let
    cacheDir = config.outputDir <> "/.mu-cache"
    pkgNameStr = fromMaybe "" config.spagoPackage
    mainRoot = case config.mainModule of
      Just mainMod | config.pruneToMain && mainMod /= "" -> mainMod
      _ -> ""
    scopeKey =
      if mainRoot == "" then ""
      else
        "v2|main=" <> mainRoot
          <> "|spago="
          <> (if config.spagoMode then "1" else "0")
          <> "|test="
          <> (if config.spagoTest then "1" else "0")
          <> "|pkg="
          <> pkgNameStr
          <> "|src="
          <> String.joinWith "," config.sources
  in
    { mainRoot
    , scopeKey
    , scopePath: cacheDir <> "/prune-scope.txt"
    , fastScopePath: cacheDir <> "/spago-fast-v1.json"
    , pkgNameStr
    }

baseCompileOptions :: FrontendConfig -> ScopePaths -> Mu.CompileOptions
baseCompileOptions config paths =
  let
    prePruneFilter =
      if paths.scopeKey == "" then Nothing
      else Just
        { scopeKey: paths.scopeKey
        , select: \nodes -> reachableNamesWithForeignCached config.foreignCache paths.mainRoot nodes
        }
  in
    (Mu.defaultCompileOptions config.outputDir)
      { cacheDir = Just (config.outputDir <> "/.mu-cache")
      , emitCoreFnJson = config.emitTcorefn
      , skipSourceUsage = not config.emitTcorefn
      , quiet = true
      , expandGlobs = false
      , forceAll = config.forceBuild || config.noCache
      , skipCacheWrite = config.noCache
      , onModuleCompiled = config.onModuleCompiled
      , pruneFilter = prePruneFilter
      , warmCache = config.warmCache
      }

compileWithFastScopeEffect
  :: FrontendConfig
  -> ScopePaths
  -> Mu.CompileOptions
  -> Effect
       ( Either String
           { proj :: SpagoProject
           , muRes :: Either (Array Mu.Diagnostic) Mu.CompileResult
           , usedFast :: Boolean
           }
       )
compileWithFastScopeEffect config paths muOpts =
  case config.cachedProject of
    Just proj | not config.forceBuild && not config.noCache && not (Array.null proj.files) -> do
      resWarm <- Mu.compileFilesWithHost Host.muHost muOpts proj.files
      case resWarm of
        Right res -> pure (Right { proj, muRes: Right res, usedFast: true })
        Left _ -> compileFull
    _ -> do
      fastHit <-
        if
          config.spagoMode && Array.null config.sources && not config.forceBuild
            && not config.noCache
            && paths.scopeKey /= "" then
          Host.tryFastSpagoScope paths.fastScopePath paths.scopePath paths.scopeKey
            "spago.yaml"
            "spago.lock"
            config.spagoTest
            paths.pkgNameStr
        else pure { ok: false, files: [], packageDirs: [], censorWarnings: [] }
      if fastHit.ok then do
        hasForeignModRefs <- anyFileHasForeignRefsCached config.foreignCache fastHit.files
        if hasForeignModRefs then compileFull
        else do
          resFast <- Mu.compileFilesWithHost Host.muHost muOpts fastHit.files
          case resFast of
            Right res -> pure $ Right
              { proj:
                  { files: fastHit.files
                  , packageDirs: fastHit.packageDirs
                  , censorWarnings: fastHit.censorWarnings
                  }
              , muRes: Right res
              , usedFast: true
              }
            Left _ -> compileFull
      else compileFull
  where
  compileFull = discoverSourcesEffect config >>= case _ of
    Left err -> pure (Left err)
    Right proj -> do
      muRes0 <- Mu.compileFilesWithHost Host.muHost muOpts proj.files
      muRes <- case muRes0 of
        Right res -> do
          missing <- hasMissingForeignTargetsCached config.foreignCache res.moduleEntries
          if missing then
            Mu.compileFilesWithHost Host.muHost (muOpts { pruneFilter = Nothing }) proj.files
          else pure muRes0
        Left _ -> pure muRes0
      pure (Right { proj, muRes, usedFast: false })

discoverSourcesEffect :: FrontendConfig -> Effect (Either String SpagoProject)
discoverSourcesEffect config = do
  eProject <-
    if config.spagoMode then
      discoverSpagoProject
        { includeTests: config.spagoTest
        , packageName: config.spagoPackage
        , workspaceDir: config.workspaceDir
        }
    else pure (Right { files: [], packageDirs: [], censorWarnings: [] })
  case eProject of
    Left err -> pure (Left err)
    Right project -> do
      explicitFiles <-
        if Array.null config.sources then pure []
        else Host.expandGlobs config.sources
      let allFiles = dedupPreserve (project.files <> explicitFiles)
      if Array.null allFiles then
        pure (Left "purjs: no PureScript source files found for --spago/--sources")
      else
        pure (Right (project { files = allFiles }))

reportCompileResultEffect
  :: FrontendConfig
  -> SpagoProject
  -> Either (Array Mu.Diagnostic) Mu.CompileResult
  -> Effect (Either String Mu.CompileResult)
reportCompileResultEffect config project = case _ of
  Left diags -> do
    if config.jsonErrors then
      Host.printLine (Mu.diagnosticsToPursJson [] diags)
    else
      for_ diags \d -> Host.printErrLine (Mu.formatDiagnosticText d)
    pure (Left ("mu frontend failed with " <> show (Array.length diags) <> " error(s)"))
  Right res -> do
    let
      censorSet = Set.fromFoldable (config.censorCodes <> project.censorWarnings)
      filteredWarnings =
        if Set.member "all" censorSet then []
        else Array.filter (\w -> not (Set.member w.code censorSet)) res.warnings
    if config.jsonErrors then
      Host.printLine (Mu.diagnosticsToPursJson filteredWarnings [])
    else
      for_ filteredWarnings \w -> Host.printErrLine (Mu.formatDiagnosticText w)
    if config.strictWarnings && not (Array.null filteredWarnings) then
      pure
        ( Left
            ( "mu frontend failed under --strict with " <> show (Array.length filteredWarnings)
                <> " warning(s)"
            )
        )
    else pure (Right res)

selectModuleEntries
  :: FrontendConfig -> Array Mu.ModuleManifestEntry -> Effect (Array Mu.ModuleManifestEntry)
selectModuleEntries config entries = case config.mainModule of
  Just mainMod | config.pruneToMain && mainMod /= "" -> do
    keep <- reachableFromEntriesWithForeignCached config.foreignCache mainMod entries
    pure (Array.filter (\e -> Set.member e.name keep) entries)
  _ -> pure entries

syncFastScopeEffect
  :: FrontendConfig
  -> ScopePaths
  -> SpagoProject
  -> Boolean
  -> Array Mu.ModuleManifestEntry
  -> Array String
  -> Effect Unit
syncFastScopeEffect config paths proj usedFast allEntries reachablePaths
  | config.noCache || paths.scopeKey == "" = pure unit
  | not (Array.any (\e -> e.name == paths.mainRoot) allEntries) =
      void (Host.writeTextFile paths.scopePath "")
  | config.spagoMode && Array.null config.sources
      && (not usedFast || Array.length reachablePaths /= Array.length proj.files) =
      void $
        Host.saveFastSpagoScope paths.fastScopePath paths.scopeKey "spago.yaml" "spago.lock"
          config.spagoTest
          paths.pkgNameStr
          proj.packageDirs
          proj.censorWarnings
          reachablePaths
  | otherwise = pure unit

readForeignRefsMaybe :: Maybe ForeignScanCache -> Array String -> Effect (Map String (Array String))
readForeignRefsMaybe mbCache paths = case mbCache of
  Just cache -> readForeignModuleRefsBatchCached cache paths
  Nothing -> readForeignModuleRefsBatch paths

reachableNamesWithForeign
  :: String -> Array { name :: String, path :: String, depsCsv :: String } -> Effect (Set String)
reachableNamesWithForeign = reachableNamesWithForeignCached Nothing

reachableNamesWithForeignCached
  :: Maybe ForeignScanCache
  -> String
  -> Array { name :: String, path :: String, depsCsv :: String }
  -> Effect (Set String)
reachableNamesWithForeignCached mbCache root nodes = do
  let
    baseDepMap = foldl
      ( \acc n -> Map.insert n.name (Array.filter (_ /= "") (String.split (Pattern ",") n.depsCsv))
          acc
      )
      Map.empty
      nodes
    pathMap = foldl (\acc n -> Map.insert n.name n.path acc) Map.empty nodes
  reachableFromDepMapWithForeign mbCache root baseDepMap pathMap

reachableFromEntriesWithForeignCached
  :: Maybe ForeignScanCache -> String -> Array Mu.ModuleManifestEntry -> Effect (Set String)
reachableFromEntriesWithForeignCached mbCache root entries = do
  let
    baseDepMap = foldl (\acc e -> Map.insert e.name e.deps acc) Map.empty entries
    pathMap = foldl (\acc e -> Map.insert e.name e.path acc) Map.empty entries
  reachableFromDepMapWithForeign mbCache root baseDepMap pathMap

reachableFromDepMapWithForeign
  :: Maybe ForeignScanCache
  -> String
  -> Map String (Array String)
  -> Map String String
  -> Effect (Set String)
reachableFromDepMapWithForeign mbCache root depMap pathMap =
  if not (Map.member root depMap) then pure (Map.keys depMap)
  else expandWave Set.empty (List.singleton root)
  where
  -- Expand PureScript imports purely in memory, then stat/read sibling `.js`
  -- files ONLY for the newly reached frontier (avoids touching unreachable files).
  expandWave visited0 frontier =
    let
      step = bfsPure visited0 Nil frontier
      addedArr = Array.fromFoldable step.added
      paths = Array.mapMaybe (\m -> Map.lookup m pathMap) addedArr
    in
      if Array.null paths then pure step.visited
      else do
        refsByPath <- readForeignRefsMaybe mbCache paths
        let
          extra = foldl
            ( \q m -> case Map.lookup m pathMap >>= \p -> Map.lookup p refsByPath of
                Nothing -> q
                Just refs -> foldl
                  (\q' r -> if Set.member r step.visited then q' else Cons r q')
                  q
                  refs
            )
            Nil
            addedArr
        case extra of
          Nil -> pure step.visited
          _ -> expandWave step.visited extra

  bfsPure visited added = case _ of
    Nil -> { visited, added }
    Cons cur rest ->
      if Set.member cur visited then bfsPure visited added rest
      else
        let
          visited' = Set.insert cur visited
          added' = Cons cur added
          deps = fromMaybe [] (Map.lookup cur depMap)
          next = foldl (\q d -> if Set.member d visited' then q else Cons d q) rest deps
        in
          bfsPure visited' added' next

hasMissingForeignTargets :: Array Mu.ModuleManifestEntry -> Effect Boolean
hasMissingForeignTargets = hasMissingForeignTargetsCached Nothing

hasMissingForeignTargetsCached
  :: Maybe ForeignScanCache -> Array Mu.ModuleManifestEntry -> Effect Boolean
hasMissingForeignTargetsCached mbCache entries = do
  let known = Set.fromFoldable (map _.name entries)
  refsByPath <- readForeignRefsMaybe mbCache (map _.path entries)
  pure $ Array.any (\refs -> Array.any (\r -> not (Set.member r known)) refs)
    (Array.fromFoldable (Map.values refsByPath))

anyFileHasForeignRefs :: Array String -> Effect Boolean
anyFileHasForeignRefs = anyFileHasForeignRefsCached Nothing

anyFileHasForeignRefsCached :: Maybe ForeignScanCache -> Array String -> Effect Boolean
anyFileHasForeignRefsCached mbCache files = do
  refsByPath <- readForeignRefsMaybe mbCache files
  pure (not (Map.isEmpty refsByPath))
