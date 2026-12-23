-- | Discover, compile and lazily restore typed source modules for purjs.
module Purjs.Frontend.Compile
  ( FrontendConfig
  , FrontendResult
  , LazyFrontendResult
  , runMuFrontend
  , runMuFrontendLazy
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
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff, throwError)
import Effect.Class (liftEffect)
import Effect.Console as Console
import Effect.Exception (error)
import Effect.Ref as Ref
import Mu.Api as Mu
import Purjs.Foreign.JsFiles (readForeignModuleRefsBatch)
import Purjs.Frontend.MuBridge (muModuleToCoreFn)
import Purjs.Frontend.MuHost as Host
import Purjs.Frontend.Path (dedupPreserve)
import Purjs.Frontend.SpagoSources (SpagoProject, discoverSpagoProject)
import PureScript.Backend.Optimizer.CoreFn (Ann, Module)
import PureScript.Backend.Optimizer.CoreFn.Sort (sortModules)

type FrontendConfig =
  { workspaceDir :: String
  , spagoMode :: Boolean
  , spagoTest :: Boolean
  , spagoPackage :: Maybe String
  , sources :: Array String
  , outputDir :: String
  , emitTcorefn :: Boolean
  , forceBuild :: Boolean
  , jsonErrors :: Boolean
  , censorCodes :: Array String
  , strictWarnings :: Boolean
  , mainModule :: Maybe String
  , pruneToMain :: Boolean
  , quiet :: Boolean
  , verbose :: Boolean
  }

type FrontendResult =
  { modules :: List (Module Ann)
  , moduleEntries :: Array Mu.ModuleManifestEntry
  }

type LazyFrontendResult =
  { orderedKeys :: Array String
  , moduleEntries :: Array Mu.ModuleManifestEntry
  , compiledMap :: Map String (Module Ann)
  , materializeKeys :: Array String -> Aff (Map String (Module Ann))
  , materializeOne :: String -> Effect (Either String (Module Ann))
  }

type ScopePaths =
  { scopeKey :: String
  , scopePath :: String
  , fastScopePath :: String
  , pkgNameStr :: String
  }

-- | Run `mu` and eagerly materialize all reachable modules (used when backend
-- | caching is disabled or `--emit-tcorefn` is requested).
runMuFrontend :: FrontendConfig -> Aff FrontendResult
runMuFrontend config = do
  lazy <- runMuFrontendLazy config
  let missingKeys = Array.filter (\k -> not (Map.member k lazy.compiledMap)) lazy.orderedKeys
  matMap <- lazy.materializeKeys missingKeys
  let
    fullMap = Map.union lazy.compiledMap matMap
    orderedMods = Array.mapMaybe (\k -> Map.lookup k fullMap) lazy.orderedKeys
  pure
    { modules: sortModules (List.fromFoldable orderedMods)
    , moduleEntries: lazy.moduleEntries
    }

-- | Run `mu` with fast-scope discovery and return compiled modules plus lazy
-- | on-demand materializers for cached modules (zero eager decoding on hits).
runMuFrontendLazy :: FrontendConfig -> Aff LazyFrontendResult
runMuFrontendLazy config = do
  let
    paths = buildScopePaths config
    muOpts = compileOptions config paths
  runCtx <- compileWithFastScope config paths muOpts
  res <- requireCompileResult config runCtx.proj runCtx.muRes
  targetEntries <- liftEffect (selectModuleEntries config res.moduleEntries)
  let
    targetSet = Set.fromFoldable (map _.name targetEntries)
    targetOrderedKeys = Array.filter (\k -> Set.member k targetSet) res.orderedKeys
    targetCompiled = Array.filter (\m -> Set.member m.modKey targetSet) res.compiled
    compiledMap = mergeConvertedModules Map.empty targetCompiled
    reachablePaths = map _.path targetEntries
  when
    ( config.spagoMode && Array.null config.sources && paths.scopeKey /= ""
        && (not runCtx.usedFast || Array.length reachablePaths /= Array.length runCtx.proj.files)
    )
    ( liftEffect $ void $
        Host.saveFastSpagoScope paths.fastScopePath paths.scopeKey "spago.yaml" "spago.lock"
          config.spagoTest
          paths.pkgNameStr
          runCtx.proj.packageDirs
          runCtx.proj.censorWarnings
          reachablePaths
    )
  when (not config.quiet && config.verbose) do
    let
      compiledCount = Map.size compiledMap
      totalCount = Array.length targetOrderedKeys
      cachedCount = totalCount - compiledCount
    liftEffect $ Console.error
      ( "[purjs] mu: " <> show compiledCount <> " compiled, " <> show cachedCount
          <> " cached ("
          <> show totalCount
          <> " total)"
          <> (if config.emitTcorefn then " [+tcorefn]" else " [in-memory]")
      )
  let
    entryPaths = Map.fromFoldable (map (\e -> Tuple e.name e.path) targetEntries)
  mat <- liftEffect $ makeMaterializer muOpts entryPaths compiledMap
  pure
    { orderedKeys: targetOrderedKeys
    , moduleEntries: targetEntries
    , compiledMap
    , materializeKeys: mat.materializeKeys
    , materializeOne: mat.materializeOne
    }

buildScopePaths :: FrontendConfig -> ScopePaths
buildScopePaths config =
  let
    cacheDir = config.outputDir <> "/.mu-cache"
    scopeKey = case config.mainModule of
      Just mainMod | config.pruneToMain && mainMod /= "" -> mainMod
      _ -> ""
  in
    { scopeKey
    , scopePath: cacheDir <> "/prune-scope.txt"
    , fastScopePath: cacheDir <> "/spago-fast-v1.json"
    , pkgNameStr: fromMaybe "" config.spagoPackage
    }

compileOptions :: FrontendConfig -> ScopePaths -> Mu.CompileOptions
compileOptions config paths =
  let
    prePruneFilter =
      if paths.scopeKey == "" then Nothing
      else Just
        { scopeKey: paths.scopeKey
        , select: \nodes -> reachableNamesWithForeign paths.scopeKey nodes
        }
  in
    (Mu.defaultCompileOptions config.outputDir)
      { cacheDir = Just (config.outputDir <> "/.mu-cache")
      , emitCoreFnJson = config.emitTcorefn
      , skipSourceUsage = not config.emitTcorefn
      , quiet = true
      , expandGlobs = false
      , forceAll = config.forceBuild
      , pruneFilter = prePruneFilter
      }

compileWithFastScope
  :: FrontendConfig
  -> ScopePaths
  -> Mu.CompileOptions
  -> Aff
       { proj :: SpagoProject
       , muRes :: Either (Array Mu.Diagnostic) Mu.CompileResult
       , usedFast :: Boolean
       }
compileWithFastScope config paths muOpts = do
  fastHit <-
    if
      config.spagoMode && Array.null config.sources && not config.forceBuild && paths.scopeKey /= "" then
      liftEffect $ Host.tryFastSpagoScope paths.fastScopePath paths.scopePath paths.scopeKey
        "spago.yaml"
        "spago.lock"
        config.spagoTest
        paths.pkgNameStr
    else pure { ok: false, files: [], packageDirs: [], censorWarnings: [] }
  if fastHit.ok then do
    hasForeignModRefs <- liftEffect (anyFileHasForeignRefs fastHit.files)
    if hasForeignModRefs then compileFull
    else do
      resFast <- liftEffect (Mu.compileFilesWithHost Host.muHost muOpts fastHit.files)
      case resFast of
        Right res -> pure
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
  compileFull = do
    proj <- discoverSources config
    muRes0 <- liftEffect (Mu.compileFilesWithHost Host.muHost muOpts proj.files)
    muRes <- case muRes0 of
      Right res -> do
        missing <- liftEffect (hasMissingForeignTargets res.moduleEntries)
        if missing then
          liftEffect
            (Mu.compileFilesWithHost Host.muHost (muOpts { pruneFilter = Nothing }) proj.files)
        else pure muRes0
      Left _ -> pure muRes0
    pure { proj, muRes, usedFast: false }

discoverSources :: FrontendConfig -> Aff SpagoProject
discoverSources config = do
  project <-
    if config.spagoMode then do
      res <- liftEffect
        ( discoverSpagoProject
            { includeTests: config.spagoTest
            , packageName: config.spagoPackage
            , workspaceDir: config.workspaceDir
            }
        )
      case res of
        Left err -> throwError (error err)
        Right proj -> pure proj
    else pure { files: [], packageDirs: [], censorWarnings: [] }
  explicitFiles <-
    if Array.null config.sources then pure []
    else liftEffect (Host.expandGlobs config.sources)
  let allFiles = dedupPreserve (project.files <> explicitFiles)
  when (Array.null allFiles) $
    throwError (error "purjs: no PureScript source files found for --spago/--sources")
  pure (project { files = allFiles })

requireCompileResult
  :: FrontendConfig
  -> SpagoProject
  -> Either (Array Mu.Diagnostic) Mu.CompileResult
  -> Aff Mu.CompileResult
requireCompileResult config project = case _ of
  Left diags -> do
    liftEffect do
      if config.jsonErrors then
        Host.printLine (Mu.diagnosticsToPursJson [] diags)
      else
        for_ diags \d -> Host.printErrLine (Mu.formatDiagnosticText d)
    throwError (error ("mu frontend failed with " <> show (Array.length diags) <> " error(s)"))
  Right res -> do
    let
      censorSet = Set.fromFoldable (config.censorCodes <> project.censorWarnings)
      filteredWarnings =
        if Set.member "all" censorSet then []
        else Array.filter (\w -> not (Set.member w.code censorSet)) res.warnings
    liftEffect do
      -- Matches `purs --json-errors`: always emit a valid JSON payload on stdout.
      if config.jsonErrors then
        Host.printLine (Mu.diagnosticsToPursJson filteredWarnings [])
      else
        for_ filteredWarnings \w -> Host.printErrLine (Mu.formatDiagnosticText w)
    when (config.strictWarnings && not (Array.null filteredWarnings)) $
      throwError
        ( error
            ( "mu frontend failed under --strict with " <> show (Array.length filteredWarnings) <>
                " warning(s)"
            )
        )
    pure res

makeMaterializer
  :: Mu.CompileOptions
  -> Map String String
  -> Map String (Module Ann)
  -> Effect
       { materializeKeys :: Array String -> Aff (Map String (Module Ann))
       , materializeOne :: String -> Effect (Either String (Module Ann))
       }
makeMaterializer muOpts entryPaths initialCompiled = do
  lock <- Host.newMuLock
  sessionRef <- Ref.new (Nothing :: Maybe Mu.CacheSession)
  loadedRef <- Ref.new initialCompiled
  let
    ensureSession = Ref.read sessionRef >>= case _ of
      Just s -> pure (Right s)
      Nothing -> Mu.openCacheSessionWithHost Host.muHost muOpts >>= case _ of
        Left err -> pure (Left err)
        Right s -> Ref.write (Just s) sessionRef *> pure (Right s)

    materializeBatchSync keys = Host.withMuLock lock \_ -> do
      cur <- Ref.read loadedRef
      let missing = Array.filter (\k -> not (Map.member k cur)) keys
      if Array.null missing then pure (Right cur)
      else ensureSession >>= case _ of
        Left err -> pure (Left err)
        Right sess -> Mu.materializeFromSessionWithHost Host.muHost sess missing Map.empty >>=
          case _ of
            Left errs ->
              pure
                ( Left
                    ("mu cache materialization failed: " <> show (Array.length errs) <> " error(s)")
                )
            Right res -> do
              Ref.write (Just res.session) sessionRef
              let updated = mergeConvertedModules cur res.modules
              Ref.write updated loadedRef
              pure (Right updated)

    materializeKeys keys =
      if Array.null keys then pure Map.empty
      else liftEffect (materializeBatchSync keys) >>= case _ of
        Left err -> throwError (error err)
        Right m -> pure m

    materializeOne name =
      materializeOneParallel lock sessionRef loadedRef ensureSession materializeBatchSync entryPaths
        name
  pure { materializeKeys, materializeOne }

materializeOneParallel
  :: Host.MuLock
  -> Ref.Ref (Maybe Mu.CacheSession)
  -> Ref.Ref (Map String (Module Ann))
  -> Effect (Either String Mu.CacheSession)
  -> (Array String -> Effect (Either String (Map String (Module Ann))))
  -> Map String String
  -> String
  -> Effect (Either String (Module Ann))
materializeOneParallel lock sessionRef loadedRef ensureSession materializeBatchSync entryPaths name =
  do
    cached <- Host.withMuLock lock \_ -> Map.lookup name <$> Ref.read loadedRef
    case cached of
      Just mod -> pure (Right mod)
      Nothing -> case Map.lookup name entryPaths of
        Nothing ->
          materializeBatchSync [ name ] >>= case _ of
            Left err -> pure (Left err)
            Right m -> pure case Map.lookup name m of
              Just mod -> Right mod
              Nothing -> Left ("mu cache did not materialize module: " <> name)
        Just sourcePath -> do
          fileRes <- Host.readTextFile sourcePath
          if not fileRes.ok then
            pure (Left ("mu: failed to read " <> sourcePath <> ": " <> fileRes.error))
          else case Mu.parseMaterializeSourceWithHost Host.muHost sourcePath fileRes.value of
            Left errs ->
              pure (Left ("mu cache parse failed: " <> show (Array.length errs) <> " error(s)"))
            Right parsed -> do
              ePrep <- Host.withMuLock lock \_ ->
                ensureSession >>= case _ of
                  Left err -> pure (Left err)
                  Right sess ->
                    Mu.prepareMaterializeFromSessionWithHost Host.muHost sess [ parsed ] >>=
                      case _ of
                        Left errs ->
                          pure
                            ( Left
                                ( "mu cache session prepare failed: "
                                    <> show (Array.length errs)
                                    <> " error(s)"
                                )
                            )
                        Right res -> do
                          Ref.write (Just res.session) sessionRef
                          pure (Right res.env)
              case ePrep of
                Left err -> pure (Left err)
                Right env -> case Mu.compilePreparedSourceWithHost Host.muHost env parsed of
                  Left errs ->
                    pure
                      ( Left
                          ( "mu cache materialization failed: " <> show (Array.length errs) <>
                              " error(s)"
                          )
                      )
                  Right compiled -> do
                    let mod = muModuleToCoreFn compiled.coreModule
                    Host.withMuLock lock \_ -> Ref.modify_ (Map.insert name mod) loadedRef
                    pure (Right mod)

selectModuleEntries
  :: FrontendConfig -> Array Mu.ModuleManifestEntry -> Effect (Array Mu.ModuleManifestEntry)
selectModuleEntries config entries = case config.mainModule of
  Just mainMod | config.pruneToMain && mainMod /= "" -> do
    keep <- reachableFromEntriesWithForeign mainMod entries
    pure (Array.filter (\e -> Set.member e.name keep) entries)
  _ -> pure entries

mergeConvertedModules
  :: Map String (Module Ann) -> Array Mu.CompiledModuleMem -> Map String (Module Ann)
mergeConvertedModules initial modules =
  let
    pairs = Host.parMap (\m -> Tuple m.modKey (muModuleToCoreFn m.coreModule)) modules
  in
    foldl (\acc (Tuple key value) -> Map.insert key value acc) initial pairs

reachableNamesWithForeign
  :: String -> Array { name :: String, path :: String, depsCsv :: String } -> Effect (Set String)
reachableNamesWithForeign root nodes = do
  let
    baseDepMap = foldl
      ( \acc n -> Map.insert n.name (Array.filter (_ /= "") (String.split (Pattern ",") n.depsCsv))
          acc
      )
      Map.empty
      nodes
    pathMap = foldl (\acc n -> Map.insert n.name n.path acc) Map.empty nodes
  reachableFromDepMapWithForeign root baseDepMap pathMap

reachableFromEntriesWithForeign
  :: String -> Array Mu.ModuleManifestEntry -> Effect (Set String)
reachableFromEntriesWithForeign root entries = do
  let
    baseDepMap = foldl (\acc e -> Map.insert e.name e.deps acc) Map.empty entries
    pathMap = foldl (\acc e -> Map.insert e.name e.path acc) Map.empty entries
  reachableFromDepMapWithForeign root baseDepMap pathMap

reachableFromDepMapWithForeign
  :: String -> Map String (Array String) -> Map String String -> Effect (Set String)
reachableFromDepMapWithForeign root depMap pathMap =
  if not (Map.member root depMap) then pure (Map.keys depMap)
  else do
    refsByPath <- readForeignModuleRefsBatch (Array.fromFoldable (Map.values pathMap))
    pure (go refsByPath Set.empty (List.singleton root))
  where
  go refsByPath visited = case _ of
    Nil -> visited
    Cons cur rest ->
      if Set.member cur visited then go refsByPath visited rest
      else
        let
          visited' = Set.insert cur visited
          baseDeps = fromMaybe [] (Map.lookup cur depMap)
          foreignDeps = case Map.lookup cur pathMap of
            Nothing -> []
            Just p -> fromMaybe [] (Map.lookup p refsByPath)
          allDeps = baseDeps <> foreignDeps
          next = foldl (\q d -> if Set.member d visited' then q else Cons d q) rest allDeps
        in
          go refsByPath visited' next

hasMissingForeignTargets :: Array Mu.ModuleManifestEntry -> Effect Boolean
hasMissingForeignTargets entries = do
  let known = Set.fromFoldable (map _.name entries)
  refsByPath <- readForeignModuleRefsBatch (map _.path entries)
  pure $ Array.any (\refs -> Array.any (\r -> not (Set.member r known)) refs)
    (Array.fromFoldable (Map.values refsByPath))

anyFileHasForeignRefs :: Array String -> Effect Boolean
anyFileHasForeignRefs files = do
  refsByPath <- readForeignModuleRefsBatch files
  pure (not (Map.isEmpty refsByPath))
