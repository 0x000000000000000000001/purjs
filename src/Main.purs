-- | Main CLI driver for purjs: run embedded mu frontend (or --from-corefn),
-- | optimize in parallel with PBO + modular incremental cache v2, and emit
-- | ES2022+ modular JavaScript, Source Maps v3, and/or single-file ESM bundles.
module Main (main, mainWithToolchain) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl, for_)
import Data.List (List)
import Data.List as List
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, isJust)
import Data.Newtype (unwrap)
import Data.Set (Set)
import Data.Set as Set
import Data.String as String
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff, runAff_, throwError)
import Effect.Class (liftEffect)
import Effect.Console as Console
import Effect.Exception (error, message)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Main.Generate as Generate
import Main.Generate.DevDirect as DevDirect
import Main.Init as Init
import Main.Options (Options)
import Main.Options as Options
import Main.Selection as Selection
import Main.Watch as Watch
import Purjs.Build.CoreFnInputs (LoadedInputs, loadCoreFnInputs)
import Purjs.Build.Metrics as Metrics
import Purjs.Build.Parallel as Parallel
import Purjs.Build.Profile as Profile
import Purjs.Build.StubCache as StubCache
import Purjs.Daemon as Daemon
import Purjs.CodeGen.Directives (loadPurjsDirectives, purjsDirectivesHash)
import Purjs.Foreign.Contracts (verifyContracts)
import Purjs.Foreign.JsFiles
  ( extractForeignModuleRefs
  , newForeignScanCache
  , resolveForeignJs
  )
import Purjs.Foreign.PureFfi (extractPureFfiRules, hashPureFfiRules)
import Purjs.Frontend.Compile
  ( FrontendConfig
  , LazyFrontendResult
  , runMuFrontend
  , runMuFrontendLazy
  )
import Purjs.Frontend.MuHost as Host
import Purjs.Frontend.MuHost.Dag as MuDag
import Purjs.Frontend.Scope (DaemonWarmState)
import PureScript.Backend.Optimizer.CoreFn (Ann, Module(..), ModuleName(..))
import PureScript.Backend.Optimizer.CoreFn.Sort (sortModules)

type Toolchain =
  { purjsVersion :: String
  , pboVersion :: String
  , backend :: String
  , nodeVersion :: String
  , v8Version :: String
  , platform :: String
  , arch :: String
  }

foreign import cliArgs :: Effect (Array String)
foreign import exitFailure :: Effect Unit
foreign import exitSuccess :: Effect Unit

main :: Effect Unit
main = run

mainWithToolchain :: Toolchain -> Effect Unit
mainWithToolchain _ = run

run :: Effect Unit
run = do
  argsRaw <- cliArgs
  let expandedArgs = Options.expandArgs argsRaw
  if Array.elem "--help" expandedArgs || Array.elem "-h" expandedArgs then
    Console.log Options.usageText
  else if
    Array.elem "--version" expandedArgs || Array.elem "-V" expandedArgs
      || Array.elem "-v" expandedArgs then
    Console.log ("purjs " <> Options.purjsVersion)
  else case Array.uncons argsRaw of
    Just { head: "init", tail } ->
      Init.runInit exitFailure tail
    Just { head: "daemon", tail } ->
      Daemon.runDaemonCommand exitFailure runBuildForDaemon tail
    _ -> case Options.parseOptions expandedArgs of
      Left err -> do
        Console.error ("[purjs] error: " <> err)
        exitFailure
      Right options -> do
        envDaemon <- Daemon.daemonEnvEnabled
        let
          useDaemon =
            not options.watch
              && not options.noDaemon
              && (options.daemon || (envDaemon && not options.noCache && not options.fromCoreFn))
        if useDaemon then do
          dRes <- Daemon.runViaDaemonClient options.daemonSocket argsRaw
          if not dRes.fallback then
            Daemon.exitWithCode dRes.exitCode
          else
            runLocal false options
        else
          runLocal true options
  where
  runLocal allowDaemonTip options = do
    MuDag.enableBatchMode
    useDevFast <-
      if options.devMode && not options.fromCoreFn && not options.emitTcorefn then
        useMuFrontend options
      else pure false
    if useDevFast && not options.watch then do
      t0 <- Metrics.now
      DevDirect.runDevBuild options >>= case _ of
        Right _ -> do
          when
            ( allowDaemonTip && Daemon.isDaemonSupported && not options.quiet
                && not options.jsonErrors
                && not options.profileBuild
                && not options.noDaemon
            )
            do
              t1 <- Metrics.now
              when (t1 - t0 >= 250.0) do
                tty <- Daemon.isInteractiveStderr
                when tty $
                  Console.error
                    "[purjs] tip: pass --daemon (or set PURJS_DAEMON=1) for ~5ms no-op / ~30ms incremental rebuilds"
          exitSuccess
        Left err -> do
          Console.error ("[purjs] error: " <> err)
          exitFailure
    else do
      let
        runOnce =
          if useDevFast then DevDirect.runDevBuildAff options
          else
            Metrics.measureWith options.quiet "backend total" \_ ->
              Profile.withProfile options.profileBuild \profile ->
                compile Nothing profile options
        action =
          if options.watch then Watch.runWatch options runOnce
          else runOnce
      runAff_ onComplete action

  runBuildForDaemon mbWarmRef options = do
    useDevFast <-
      if options.devMode && not options.fromCoreFn && not options.emitTcorefn then
        useMuFrontend options
      else pure false
    if useDevFast then
      DevDirect.runDevBuildWithWarm mbWarmRef options >>= case _ of
        Right _ -> pure 0
        Left err -> do
          Console.error ("[purjs] error: " <> err)
          pure 1
    else do
      let
        runOnce =
          Metrics.measureWith options.quiet "backend total" \_ ->
            Profile.withProfile options.profileBuild \profile ->
              compile mbWarmRef profile options
      Daemon.runAffSync runOnce >>= case _ of
        Right _ -> pure 0
        Left err -> do
          Console.error ("[purjs] error: " <> err)
          pure 1

  onComplete = case _ of
    Right _ -> exitSuccess
    Left err -> do
      Console.error ("[purjs] error: " <> message err)
      exitFailure

compile :: Maybe (Ref DaemonWarmState) -> Profile.Profile -> Options -> Aff Unit
compile mbWarmRef profile options = do
  defaultJ <- liftEffect Parallel.defaultJobs
  let jobs = max 1 (fromMaybe defaultJ options.jobs)
  loaded <- loadInputs mbWarmRef profile jobs options
  let allModulesArr = Array.fromFoldable loaded.modules
  targetMains <- case Selection.selectTargetMains options.mainModule allModulesArr of
    Left err -> throwError (error err)
    Right ms -> pure ms
  allForeignMap <-
    liftEffect
      ( Profile.measureEffect profile "ffi" ""
          (resolveForeignJs options.ffiDirs allModulesArr)
      ) >>= case _ of
      Left errs -> throwError (error (String.joinWith "\n" errs))
      Right m -> pure m
  let
    extraForeignDeps = Array.foldl
      ( \acc (ModuleName mn) -> case Map.lookup (ModuleName mn) allForeignMap of
          Nothing -> acc
          Just src ->
            let
              refs = extractForeignModuleRefs src
            in
              if Array.null refs then acc else Map.insert mn refs acc
      )
      Map.empty
      (Array.fromFoldable (Map.keys allForeignMap))
    selectedModules = Selection.selectModules extraForeignDeps targetMains loaded.modules
    verifiedContracts =
      if options.devMode then Set.empty
      else verifyContracts allForeignMap
    pureFfiRules =
      if options.devMode then Map.empty
      else extractPureFfiRules allForeignMap
    pureFfiHash = hashPureFfiRules pureFfiRules
  directives <- loadPurjsDirectives
  Generate.generate
    { profile
    , options
    , jobs
    , directives
    , directivesHash: purjsDirectivesHash
    , foreignMap: allForeignMap
    , verifiedContracts
    , pureFfiRules
    , pureFfiHash
    , digests: loaded.digests
    , cacheable: loaded.cacheable
    , targetMains
    , prepareFresh: loaded.prepareFresh
    , materializeAll: loaded.materializeAll
    , modules: selectedModules
    }

useMuFrontend :: Options -> Effect Boolean
useMuFrontend options =
  if options.spagoMode || not (Array.null options.sources) then pure true
  else if options.fromCoreFn then pure false
  else do
    hasYaml <- Host.fileExists "spago.yaml"
    if not hasYaml then pure false
    else not <$> Host.hasCorefnOutput options.outputDir

loadInputs
  :: Maybe (Ref DaemonWarmState) -> Profile.Profile -> Int -> Options -> Aff LoadedInputs
loadInputs mbWarmRef profile jobs options = do
  useMu <- liftEffect $ useMuFrontend options
  if useMu then loadMuInputs mbWarmRef options
  else do
    when (not options.fromCoreFn && not options.explicitOutputDir) do
      hasOut <- liftEffect $ Host.fileExists options.outputDir
      when (not hasOut)
        $ throwError
        $ error
            ( "no spago.yaml, --sources, or pre-generated " <> options.outputDir
                <>
                  "/ found in this directory. Run 'purjs init <dir>' to create a starter project, or 'purjs --help' for usage."
            )
    Metrics.measureDetailed options.quiet (options.verbose || options.profileBuild)
      "load TAST + sort"
      \_ ->
        loadCoreFnInputs profile jobs options.outputDir

loadMuInputs :: Maybe (Ref DaemonWarmState) -> Options -> Aff LoadedInputs
loadMuInputs mbWarmRef options = do
  foreignCache <- liftEffect newForeignScanCache
  warmState <- liftEffect case mbWarmRef of
    Nothing -> pure { muCache: Nothing, project: Nothing }
    Just r -> Ref.read r
  let
    detailed = options.verbose || options.profileBuild
    lazyEligible = not options.noCache && not options.emitTcorefn
    frontendCfg =
      { workspaceDir: "."
      , spagoMode: options.spagoMode || Array.null options.sources
      , spagoTest: options.spagoTest
      , spagoPackage: options.spagoPackage
      , sources: options.sources
      , outputDir: options.outputDir
      , emitTcorefn: options.emitTcorefn
      , forceBuild: options.forceBuild
      , noCache: options.noCache
      , jsonErrors: options.jsonErrors
      , censorCodes: options.censorCodes
      , strictWarnings: options.strictWarnings
      , mainModule: options.mainModule
      , pruneToMain: isJust options.mainModule && not options.emitTcorefn
      , quiet: options.quiet
      , verbose: detailed
      , foreignCache: Just foreignCache
      , onModuleCompiled: Nothing
      , warmCache: warmState.muCache
      , cachedProject: warmState.project
      }
  Metrics.measureDetailed options.quiet detailed "mu frontend" \_ ->
    if not lazyEligible then do
      res <- runMuFrontend frontendCfg
      liftEffect $ for_ mbWarmRef \r ->
        Ref.write { muCache: res.warmCache, project: Just res.spagoProject } r
      let
        digests = Map.fromFoldable $
          map (\e -> Tuple e.name e.digest) res.moduleEntries
      pure
        { modules: res.modules
        , digests
        , cacheable: true
        , prepareFresh: pure
        , materializeAll: pure
        }
    else loadMuInputsLazy mbWarmRef options frontendCfg

loadMuInputsLazy
  :: Maybe (Ref DaemonWarmState) -> Options -> FrontendConfig -> Aff LoadedInputs
loadMuInputsLazy mbWarmRef options cfg = do
  lazy <- runMuFrontendLazy cfg
  liftEffect $ for_ mbWarmRef \r ->
    Ref.write { muCache: lazy.warmCache, project: Just lazy.spagoProject } r
  let
    stubsPath = options.outputDir <> "/.mu-cache/purjs-stubs-v1.bin"
    entryByName = Map.fromFoldable (map (\e -> Tuple e.name e) lazy.moduleEntries)
  diskStubs <- liftEffect $ StubCache.loadStubs stubsPath
  let
    needEager = Array.filter
      ( \k -> not (Map.member k lazy.compiledMap) &&
          case Map.lookup k entryByName, Map.lookup k diskStubs of
            Just e, Just s | s.digest == e.digest -> false
            _, _ -> true
      )
      lazy.orderedKeys
  eagerMat <- lazy.materializeKeys needEager
  let
    realMap = Map.union lazy.compiledMap eagerMat
    updatedStubs = foldl
      ( \acc (Tuple k mod) -> case Map.lookup k entryByName of
          Just e -> Map.insert k (StubCache.extractStub e.digest mod) acc
          Nothing -> acc
      )
      diskStubs
      (Map.toUnfoldable realMap :: Array _)
  when (not (Map.isEmpty realMap))
    $ liftEffect
    $ StubCache.saveStubs stubsPath updatedStubs
  let
    built = Array.mapMaybe (buildOne realMap entryByName updatedStubs) lazy.orderedKeys
    placeholderNames = Set.fromFoldable $
      Array.mapMaybe
        (\(Tuple (Module m) isStub) -> if isStub then Just (unwrap m.name) else Nothing)
        built
    orderedMods = map (\(Tuple m _) -> m) built
    digests = Map.fromFoldable $ map (\e -> Tuple e.name e.digest) lazy.moduleEntries
    hooks = makeLazyHooks lazy placeholderNames
  pure
    { modules: sortModules (List.fromFoldable orderedMods)
    , digests
    , cacheable: true
    , prepareFresh: hooks.prepareFresh
    , materializeAll: hooks.materializeAll
    }
  where
  buildOne realMap entryByName stubs k = case Map.lookup k realMap of
    Just mod -> Just (Tuple mod false)
    Nothing -> case Map.lookup k entryByName, Map.lookup k stubs of
      Just e, Just s -> Just (Tuple (StubCache.makePlaceholderModule e s) true)
      _, _ -> Nothing

makeLazyHooks
  :: LazyFrontendResult
  -> Set String
  -> { prepareFresh :: Module Ann -> Aff (Module Ann)
     , materializeAll :: List (Module Ann) -> Aff (List (Module Ann))
     }
makeLazyHooks lazy placeholderNames = { prepareFresh, materializeAll }
  where
  prepareFresh mod@(Module m) =
    if not (Set.member (unwrap m.name) placeholderNames) then pure mod
    else liftEffect (lazy.materializeOne (unwrap m.name)) >>= case _ of
      Left err -> throwError (error err)
      Right actual -> pure actual

  materializeAll mods =
    let
      missing = Array.filter (\k -> Set.member k placeholderNames)
        (map (\(Module m) -> unwrap m.name) (Array.fromFoldable mods))
    in
      if Array.null missing then pure mods
      else do
        mat <- lazy.materializeKeys missing
        traverse
          ( \mod@(Module m) ->
              if not (Set.member (unwrap m.name) placeholderNames) then pure mod
              else case Map.lookup (unwrap m.name) mat of
                Just actual -> pure actual
                Nothing -> throwError (error ("Missing materialized module: " <> unwrap m.name))
          )
          mods
