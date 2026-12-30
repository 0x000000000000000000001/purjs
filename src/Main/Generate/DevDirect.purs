-- | Direct `Effect`-based `--dev` build pipeline: runs `mu` in fast mode,
-- | emits ES modules directly via `Purjs.CodeGen.DevDirect` in parallel, and
-- | skips PBO, `MuBridge`, `TastPass`, `ModuleCache`, and `Effect.Aff`.
module Main.Generate.DevDirect
  ( runDevBuild
  , runDevBuildWithWarm
  , runDevBuildAff
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl, for_)
import Data.List (List(..))
import Data.List as List
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, isJust)
import Data.Set (Set)
import Data.Set as Set
import Data.String as String
import Data.String.Pattern (Pattern(..))
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff, throwError)
import Effect.Class (liftEffect)
import Effect.Exception (error)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Main.Generate.DevStream
  ( DevStreamState
  , devStampValue
  , emitDevSharedOutputs
  , emitOneModule
  , emptyStreamState
  , initDevStream
  , writeCachedForeigns
  )
import Main.Options (EmissionMode(..), Options)
import Mu.Api as Mu
import Purjs.Build.FileEmission (syncEmittedModules)
import Purjs.Build.Metrics as Metrics
import Purjs.Build.Parallel as Parallel
import Purjs.Build.Profile as Profile
import Purjs.Foreign.JsFiles
  ( ForeignScanCache
  , extractForeignModuleRefs
  , newForeignScanCache
  , resolveForeignJsBySpecsCached
  )
import Purjs.Frontend.DevCompile (DevFrontendResult, runMuFrontendDevDirect)
import Purjs.Frontend.MuHost as Host
import Purjs.Frontend.MuHost.Fs as HostFs
import Purjs.Frontend.Path (dedupKeepLast, joinPath)
import Purjs.Frontend.Scope (DaemonWarmState)
import PureScript.Backend.Optimizer.CoreFn (ModuleName(..))

runDevBuildAff :: Options -> Aff Unit
runDevBuildAff options =
  liftEffect (runDevBuild options) >>= case _ of
    Right _ -> pure unit
    Left err -> throwError (error err)

runDevBuild :: Options -> Effect (Either String Unit)
runDevBuild = runDevBuildWithWarm Nothing

runDevBuildWithWarm :: Maybe (Ref DaemonWarmState) -> Options -> Effect (Either String Unit)
runDevBuildWithWarm mbWarmRef options =
  Metrics.measureWithEffect options.quiet "backend total" \_ ->
    Profile.withProfileEffect options.profileBuild \profile ->
      compileDevDirect mbWarmRef profile options

compileDevDirect
  :: Maybe (Ref DaemonWarmState) -> Profile.Profile -> Options -> Effect (Either String Unit)
compileDevDirect mbWarmRef profile options = do
  defaultJ <- Parallel.defaultJobs
  foreignCache <- newForeignScanCache
  mbStream <- initDevStream profile options foreignCache
  warmState <- case mbWarmRef of
    Nothing -> pure { muCache: Nothing, project: Nothing }
    Just r -> Ref.read r
  let
    jobs = max 1 (fromMaybe defaultJ options.jobs)
    detailed = options.verbose || options.profileBuild
    frontendCfg =
      { workspaceDir: "."
      , spagoMode: options.spagoMode || Array.null options.sources
      , spagoTest: options.spagoTest
      , spagoPackage: options.spagoPackage
      , sources: options.sources
      , outputDir: options.outputDir
      , emitTcorefn: false
      , forceBuild: options.forceBuild
      , noCache: options.noCache
      , jsonErrors: options.jsonErrors
      , censorCodes: options.censorCodes
      , strictWarnings: options.strictWarnings
      , mainModule: options.mainModule
      , pruneToMain: isJust options.mainModule
      , quiet: options.quiet
      , verbose: detailed
      , foreignCache: Just foreignCache
      , onModuleCompiled: map _.onModuleCompiled mbStream
      , warmCache: warmState.muCache
      , cachedProject: warmState.project
      }
  eRes <- Metrics.measureDetailedEffect options.quiet detailed "mu frontend" \_ ->
    runMuFrontendDevDirect frontendCfg
  case eRes of
    Left err -> do
      for_ mbStream _.drain
      pure (Left err)
    Right front -> do
      for_ mbWarmRef \r ->
        Ref.write { muCache: front.warmCache, project: Just front.spagoProject } r
      eStreamed <- case mbStream of
        Just h -> h.readState
        Nothing -> pure (Right emptyStreamState)
      case eStreamed of
        Left err -> pure (Left err)
        Right streamed ->
          Metrics.measureDetailedEffect options.quiet detailed "emit (dev-direct)" \_ ->
            emitDevBuild profile options jobs foreignCache streamed front

emitDevBuild
  :: Profile.Profile
  -> Options
  -> Int
  -> ForeignScanCache
  -> DevStreamState
  -> DevFrontendResult
  -> Effect (Either String Unit)
emitDevBuild profile options jobs foreignCache streamed front = do
  let
    compiledMap0 = Map.fromFoldable (map (\m -> Tuple m.modKey m) front.compiled)
    entryByName = Map.fromFoldable (map (\e -> Tuple e.name e) front.moduleEntries)
    uniqueEntries = Array.fromFoldable (Map.values entryByName)
    orderedKeys = dedupKeepLast front.orderedKeys
  eMains <- resolveTargetMains options orderedKeys front streamed compiledMap0 entryByName
  case eMains of
    Left err -> pure (Left err)
    Right { targetMains, extraCompiled } -> do
      let compiledMap1 = Map.union extraCompiled compiledMap0
      eForeign <- Profile.measureEffect profile "ffi" ""
        ( resolveForeignsForDev options foreignCache streamed.emitted uniqueEntries
            compiledMap1
        )
      case eForeign of
        Left errs -> pure (Left (String.joinWith "\n" errs))
        Right foreignMap -> do
          let
            selectedKeys = selectDevKeys options.mainModule targetMains uniqueEntries
              foreignMap
              orderedKeys
            emitModular = options.emission /= EmitBundleOnly
            emitBundle = options.emission /= EmitModular
          ePlan <- planEmitKeys options emitModular emitBundle selectedKeys compiledMap1
          let
            remKeys = Array.filter (\k -> not (Set.member k streamed.emitted)) ePlan.emitKeys
            needMat = Array.filter (\k -> not (Map.member k compiledMap1)) remKeys
          eMat <- front.materializeMuKeys needMat
          case eMat of
            Left err -> pure (Left err)
            Right matMods -> do
              let
                allReady = foldl (\m cm -> Map.insert cm.modKey cm m) compiledMap1 matMods
                toEmit = Array.mapMaybe (\k -> Map.lookup k allReady) remKeys
                emittedSet = Set.union streamed.emitted (Set.fromFoldable remKeys)
              outcomes <- Parallel.parMapEffect jobs
                (emitOneModule profile options emitModular emitBundle ePlan.fullRebuild foreignMap)
                toEmit
              when emitModular do
                writeCachedForeigns options foreignMap selectedKeys emittedSet
              emitDevSharedOutputs profile options emitModular emitBundle ePlan.fullRebuild
                targetMains
                streamed.runtimeHelpers
                outcomes
              when emitModular $
                syncEmittedModules options.outputDir (isJust options.mainModule) selectedKeys []
              pure (Right unit)

resolveTargetMains
  :: Options
  -> Array String
  -> DevFrontendResult
  -> DevStreamState
  -> Map String Mu.CompiledModuleMem
  -> Map String Mu.ModuleManifestEntry
  -> Effect
       ( Either String
           { targetMains :: Array String, extraCompiled :: Map String Mu.CompiledModuleMem }
       )
resolveTargetMains options orderedKeys front streamed compiledMap entryByName =
  case options.mainModule of
    Just target ->
      if not (Map.member target entryByName) then
        pure (Left ("Module not found: " <> target))
      else checkOneMain options front streamed compiledMap target >>= case _ of
        Left err -> pure (Left err)
        Right { hasMain, extra } ->
          if hasMain then pure (Right { targetMains: [ target ], extraCompiled: extra })
          else pure (Left ("Module " <> target <> " does not export `main`"))
    Nothing ->
      if not (Map.isEmpty front.interfaces) || not (Map.isEmpty compiledMap) then do
        let
          mains = Array.filter
            ( \k ->
                if Set.member k streamed.emitted then Set.member k streamed.mainExports
                else case Map.lookup k compiledMap of
                  Just cm -> Array.elem "main" cm.coreModule.exports
                  Nothing -> case Map.lookup (String.split (Pattern ".") k) front.interfaces of
                    Just iface -> Map.member "main" iface.values
                    Nothing -> false
            )
            orderedKeys
        pure (Right { targetMains: mains, extraCompiled: Map.empty })
      else do
        let paths = map (\k -> joinPath (joinPath options.outputDir k) "main.mjs") orderedKeys
        stats <- HostFs.statFilesPar paths
        let
          mains = Array.mapMaybe
            (\(Tuple k s) -> if s.exists then Just k else Nothing)
            (Array.zip orderedKeys stats)
        pure (Right { targetMains: mains, extraCompiled: Map.empty })

checkOneMain
  :: Options
  -> DevFrontendResult
  -> DevStreamState
  -> Map String Mu.CompiledModuleMem
  -> String
  -> Effect (Either String { hasMain :: Boolean, extra :: Map String Mu.CompiledModuleMem })
checkOneMain options front streamed compiledMap target
  | Set.member target streamed.emitted =
      pure (Right { hasMain: Set.member target streamed.mainExports, extra: Map.empty })
  | otherwise = case Map.lookup target compiledMap of
      Just cm -> pure (Right { hasMain: Array.elem "main" cm.coreModule.exports, extra: Map.empty })
      Nothing -> case Map.lookup (String.split (Pattern ".") target) front.interfaces of
        Just iface -> pure (Right { hasMain: Map.member "main" iface.values, extra: Map.empty })
        Nothing -> do
          hasEntry <- Host.fileExists (joinPath (joinPath options.outputDir target) "main.mjs")
          if hasEntry then pure (Right { hasMain: true, extra: Map.empty })
          else front.materializeMuKeys [ target ] >>= case _ of
            Left err -> pure (Left err)
            Right mods -> case Array.head mods of
              Just cm ->
                pure $ Right
                  { hasMain: Array.elem "main" cm.coreModule.exports
                  , extra: Map.singleton target cm
                  }
              Nothing -> pure (Left ("Module not found: " <> target))

resolveForeignsForDev
  :: Options
  -> ForeignScanCache
  -> Set String
  -> Array Mu.ModuleManifestEntry
  -> Map String Mu.CompiledModuleMem
  -> Effect (Either (Array String) (Map ModuleName String))
resolveForeignsForDev options foreignCache streamedEmitted entries compiledMap =
  let
    specs = Array.mapMaybe toSpec entries
  in
    resolveForeignJsBySpecsCached foreignCache options.ffiDirs specs
  where
  toSpec e
    | Set.member e.name streamedEmitted = Nothing
    | otherwise = case Map.lookup e.name compiledMap of
        Just cm ->
          if Array.null cm.coreModule.foreigns then Nothing
          else Just { name: ModuleName e.name, path: cm.modulePath, required: true }
        Nothing ->
          Just { name: ModuleName e.name, path: e.path, required: false }

selectDevKeys
  :: Maybe String
  -> Array String
  -> Array Mu.ModuleManifestEntry
  -> Map ModuleName String
  -> Array String
  -> Array String
selectDevKeys mbMain targetMains entries foreignMap orderedKeys
  | isJust mbMain || Array.null targetMains = orderedKeys
  | otherwise =
      let
        depMap = foldl
          ( \acc e ->
              let
                ffiDeps = case Map.lookup (ModuleName e.name) foreignMap of
                  Nothing -> []
                  Just src -> extractForeignModuleRefs src
              in
                Map.insert e.name (e.deps <> ffiDeps) acc
          )
          Map.empty
          entries
        keep = collectReachable depMap Set.empty (List.fromFoldable targetMains)
      in
        Array.filter (\k -> Set.member k keep) orderedKeys
      where
      collectReachable depMap = go
        where
        go visited = case _ of
          Nil -> visited
          Cons cur rest ->
            if Set.member cur visited then go visited rest
            else
              let
                visited' = Set.insert cur visited
                next = case Map.lookup cur depMap of
                  Nothing -> rest
                  Just ds -> foldl (\q d -> if Set.member d visited' then q else Cons d q) rest ds
              in
                go visited' next

planEmitKeys
  :: Options
  -> Boolean
  -> Boolean
  -> Array String
  -> Map String Mu.CompiledModuleMem
  -> Effect { emitKeys :: Array String, fullRebuild :: Boolean }
planEmitKeys options emitModular emitBundle selectedKeys compiledMap = do
  if options.noCache || options.forceBuild || emitBundle then
    pure { emitKeys: selectedKeys, fullRebuild: true }
  else do
    stampRes <- Host.readTextFile (joinPath options.outputDir ".purjs-dev-stamp")
    let stampOk = stampRes.ok && stampRes.value == devStampValue
    if not stampOk then pure { emitKeys: selectedKeys, fullRebuild: true }
    else if not emitModular then pure { emitKeys: [], fullRebuild: false }
    else do
      let cachedKeys = Array.filter (\k -> not (Map.member k compiledMap)) selectedKeys
      if Array.null cachedKeys then pure { emitKeys: selectedKeys, fullRebuild: true }
      else do
        let
          idxPaths = map (\k -> joinPath (joinPath options.outputDir k) "index.js") cachedKeys
          mapPaths =
            if options.sourceMaps then
              map (\k -> joinPath (joinPath options.outputDir k) "index.js.map") cachedKeys
            else []
        stats <- HostFs.statFilesPar (idxPaths <> mapPaths)
        let
          missingPaths = Set.fromFoldable
            (Array.mapMaybe (\s -> if not s.exists then Just s.path else Nothing) stats)
          missingKeys = Array.filter
            ( \k ->
                let
                  dir = joinPath options.outputDir k
                in
                  Set.member (joinPath dir "index.js") missingPaths
                    || (options.sourceMaps && Set.member (joinPath dir "index.js.map") missingPaths)
            )
            cachedKeys
          missingSet = Set.fromFoldable missingKeys
          emitKeys = Array.filter (\k -> Map.member k compiledMap || Set.member k missingSet)
            selectedKeys
        pure
          { emitKeys
          , fullRebuild: Array.length emitKeys == Array.length selectedKeys
          }
