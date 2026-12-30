-- | Main CLI driver for purjs: run embedded mu frontend (or --from-corefn),
-- | optimize in parallel with PBO + modular incremental cache v2, and emit
-- | ES2022+ modular JavaScript, Source Maps v3, and/or single-file ESM bundles.
module Main (main, mainWithToolchain) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.List (List)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, isJust)
import Data.Newtype (unwrap)
import Data.Set as Set
import Data.String as String
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff, runAff_, throwError)
import Effect.Class (liftEffect)
import Effect.Console as Console
import Effect.Exception (error, message)
import Effect.Ref (Ref)
import Main.Generate as Generate
import Main.Generate.DevDirect as DevDirect
import Main.Init as Init
import Main.Load (loadInputs, useMuFrontend)
import Main.Options (Options)
import Main.Options as Options
import Main.Selection as Selection
import Main.Watch as Watch
import Purjs.Analysis.PurlogDemand
  ( applyDemandToDigests
  , applyDemandToModules
  , computeJsDemandForRoots
  , formatDemandStats
  , isPurlogDisabledEnv
  , pruneModuleWithDemand
  )
import Purjs.Build.FileEmission (syncEmittedModules)
import Purjs.Build.Metrics as Metrics
import Purjs.Build.Parallel as Parallel
import Purjs.Build.Profile as Profile
import Purjs.CodeGen.Directives (loadPurjsDirectives, purjsDirectivesHash)
import Purjs.Daemon as Daemon
import Purjs.Foreign.Contracts (verifyContracts)
import Purjs.Foreign.JsFiles (extractForeignModuleRefs, resolveForeignJs)
import Purjs.Foreign.PureFfi (extractPureFfiRules, hashPureFfiRules)
import Purjs.Frontend.MuHost.Dag as MuDag
import Purjs.Frontend.Scope (DaemonWarmState)
import PureScript.Backend.Optimizer.CoreFn (Ann, Module(..), ModuleName(..))
import Purlog.Demand (DemandResult, ModuleFacts, emptyDemand)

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

runLocal :: Boolean -> Options -> Effect Unit
runLocal allowDaemonTip options = do
  MuDag.enableBatchMode
  useDevFast <-
    if
      options.devMode && not options.fromCoreFn && not options.emitTcorefn
        && Array.null options.extraRoots then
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
  where
  onComplete = case _ of
    Right _ -> exitSuccess
    Left err -> do
      Console.error ("[purjs] error: " <> message err)
      exitFailure

runBuildForDaemon :: Maybe (Ref DaemonWarmState) -> Options -> Effect Int
runBuildForDaemon mbWarmRef options = do
  useDevFast <-
    if
      options.devMode && not options.fromCoreFn && not options.emitTcorefn
        && Array.null options.extraRoots then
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

compile :: Maybe (Ref DaemonWarmState) -> Profile.Profile -> Options -> Aff Unit
compile mbWarmRef profile options = do
  defaultJ <- liftEffect Parallel.defaultJobs
  let jobs = max 1 (fromMaybe defaultJ options.jobs)
  loaded <- loadInputs mbWarmRef profile jobs options
  let allModulesArr = Array.fromFoldable loaded.modules
  rootSel <- case Selection.selectTargetRoots options.mainModule options.extraRoots allModulesArr of
    Left err -> throwError (error err)
    Right sel -> pure sel
  let targetMains = rootSel.targetMains
  allForeignMap <-
    liftEffect
      (Profile.measureEffect profile "ffi" "" (resolveForeignJs options.ffiDirs allModulesArr)) >>=
      case _ of
        Left errs -> throwError (error (String.joinWith "\n" errs))
        Right m -> pure m
  let
    extraForeignDeps = collectExtraForeignDeps allForeignMap
    selectedModules = Selection.selectModules extraForeignDeps rootSel.reachableRoots loaded.modules
  purlogDemand <- liftEffect $ computeReleaseDemand profile options rootSel.reachableRoots
    selectedModules
    loaded.demandFacts
    allForeignMap
  let
    activeModules = applyDemandToModules purlogDemand selectedModules
    activeDigests = applyDemandToDigests purlogDemand loaded.digests
    activePrepareFresh =
      if purlogDemand.enabled then \m -> pruneModuleWithDemand purlogDemand <$> loaded.prepareFresh
        m
      else loaded.prepareFresh
    activeMaterializeAll =
      if purlogDemand.enabled then \ms -> map (pruneModuleWithDemand purlogDemand) <$>
        loaded.materializeAll ms
      else loaded.materializeAll
    verifiedContracts = if options.devMode then Set.empty else verifyContracts allForeignMap
    pureFfiRules = if options.devMode then Map.empty else extractPureFfiRules allForeignMap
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
    , pureFfiHash: hashPureFfiRules pureFfiRules
    , digests: activeDigests
    , cacheable: loaded.cacheable
    , targetMains
    , prepareFresh: activePrepareFresh
    , materializeAll: activeMaterializeAll
    , modules: activeModules
    }
  liftEffect $ syncReleaseEmittedModules options activeModules selectedModules

computeReleaseDemand
  :: Profile.Profile
  -> Options
  -> Array String
  -> List (Module Ann)
  -> Map.Map String ModuleFacts
  -> Map.Map ModuleName String
  -> Effect DemandResult
computeReleaseDemand profile options reachableRoots selectedModules demandFacts allForeignMap = do
  noPurlog <- isPurlogDisabledEnv
  let
    explicitRoots = isJust options.mainModule || not (Array.null options.extraRoots)
    usePurlog = not options.devMode && explicitRoots && not (Array.null reachableRoots)
      && not noPurlog
  demand <-
    if usePurlog then Profile.measurePure profile "purlog" "" \_ ->
      computeJsDemandForRoots reachableRoots (Array.fromFoldable selectedModules) demandFacts
        allForeignMap
    else pure emptyDemand
  when (demand.enabled && (options.verbose || options.profileBuild)) $
    Console.error (formatDemandStats demand)
  pure demand

syncReleaseEmittedModules
  :: Options -> List (Module Ann) -> List (Module Ann) -> Effect Unit
syncReleaseEmittedModules options activeModules selectedModules =
  when (options.emission /= Options.EmitBundleOnly) do
    let
      activeNames = map (\(Module m) -> unwrap m.name) (Array.fromFoldable activeModules)
      selectedNames = map (\(Module m) -> unwrap m.name) (Array.fromFoldable selectedModules)
      pruneStale = isJust options.mainModule || not (Array.null options.extraRoots)
    syncEmittedModules options.outputDir pruneStale activeNames selectedNames

collectExtraForeignDeps :: Map.Map ModuleName String -> Map.Map String (Array String)
collectExtraForeignDeps allForeignMap = Array.foldl
  ( \acc (Tuple (ModuleName mn) src) ->
      let
        refs = extractForeignModuleRefs src
      in
        if Array.null refs then acc else Map.insert mn refs acc
  )
  Map.empty
  (Map.toUnfoldable allForeignMap :: Array (Tuple ModuleName String))
