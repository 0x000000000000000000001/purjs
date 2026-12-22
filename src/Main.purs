-- | Main CLI driver for purjs: run embedded mu frontend, optimize with PBO,
-- | and emit ES2022+ modular JavaScript and/or single-file ESM bundles.
module Main (main, mainWithToolchain) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (for_)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set as Set
import Data.String as String
import Effect (Effect)
import Effect.Aff (Aff, runAff_, throwError)
import Effect.Class (liftEffect)
import Effect.Console as Console
import Effect.Exception (error, message)
import Effect.Ref as Ref
import Main.Init as Init
import Main.Options (EmissionMode(..), Options)
import Main.Options as Options
import Main.Selection as Selection
import Purjs.Build.FileEmission (mkdirAndWriteIfChanged)
import Purjs.Build.Metrics as Metrics
import Purjs.CodeGen.Convert
  ( CtorMetaMap
  , FnArityMap
  , codegenModule
  , defaultCodegenOptions
  , extractModuleCtors
  )
import Purjs.CodeGen.Directives (loadPurjsDirectives)
import Purjs.CodeGen.Foreign (jsForeignSemantics)
import Purjs.Foreign.Contracts (verifyContracts)
import Purjs.Foreign.JsFiles (resolveForeignJs)
import Purjs.Frontend.Compile (runMuFrontend)
import Purjs.Frontend.MuHost as Host
import Purjs.Frontend.MuHost.Dag as MuDag
import Purjs.Frontend.Path (joinPath)
import Purjs.Printer (BundleModuleInput, printBundle, printEntrypoint, printModule, printRuntime)
import Purjs.RuntimeNames as RN
import Purjs.TastPass.Pipeline as TastPass
import Purjs.TastPass.StaticSpec.Support (StaticDicts)
import PureScript.Backend.Optimizer.Builder (buildModulesWithObservationAndProfile)
import PureScript.Backend.Optimizer.CoreFn (ModuleName(..))
import PureScript.Backend.Optimizer.Semantics (OptimizationProfile(..))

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
    _ -> case Options.parseOptions expandedArgs of
      Left err -> do
        Console.error ("[purjs] error: " <> err)
        exitFailure
      Right options -> do
        MuDag.enableBatchMode
        let
          runBuild =
            Metrics.measureWith options.quiet "backend total" \_ ->
              compile options
        runAff_ onComplete runBuild
  where
  onComplete = case _ of
    Right _ -> exitSuccess
    Left err -> do
      Console.error ("[purjs] error: " <> message err)
      exitFailure

compile :: Options -> Aff Unit
compile options = do
  hasSpago <- liftEffect (Host.fileExists "spago.yaml")
  let
    spagoMode = options.spagoMode || (Array.null options.sources && hasSpago)
    frontendCfg =
      { workspaceDir: "."
      , spagoMode
      , spagoTest: options.spagoTest
      , spagoPackage: options.spagoPackage
      , sources: options.sources
      , outputDir: options.outputDir
      , emitTcorefn: options.emitTcorefn
      , forceBuild: options.forceBuild
      , jsonErrors: options.jsonErrors
      , censorCodes: options.censorCodes
      , strictWarnings: options.strictWarnings
      , mainModule: options.mainModule
      , pruneToMain: true
      , quiet: options.quiet
      , verbose: options.verbose
      }
  loaded <- Metrics.measureDetailed options.quiet options.verbose "mu frontend" \_ ->
    runMuFrontend frontendCfg
  let allModulesArr = Array.fromFoldable loaded.modules
  targetMains <- case Selection.selectTargetMains options.mainModule allModulesArr of
    Left err -> throwError (error err)
    Right ms -> pure ms
  let
    selectedModules = Selection.selectModules targetMains loaded.modules
    selectedArr = Array.fromFoldable selectedModules
  foreignMap <- liftEffect (resolveForeignJs options.ffiDirs selectedArr) >>= case _ of
    Left errs -> throwError (error (String.joinWith "\n" errs))
    Right m -> pure m
  let verifiedContracts = verifyContracts foreignMap
  directives <- loadPurjsDirectives
  runtimeHelpersRef <- liftEffect (Ref.new Set.empty)
  ctorMetaRef <- liftEffect (Ref.new (Map.empty :: CtorMetaMap))
  fnArityRef <- liftEffect (Ref.new (Map.empty :: FnArityMap))
  crossDictsRef <- liftEffect (Ref.new (Map.empty :: StaticDicts))
  bundleInputsRef <- liftEffect (Ref.new ([] :: Array BundleModuleInput))
  let
    profile = if options.devMode then Dev else Release
    emitModular = options.emission /= EmitBundleOnly
    emitBundle = options.emission /= EmitModular
    codegenOpts = defaultCodegenOptions
    buildOpts =
      { directives
      , rewriteLimit: options.rewriteLimit
      , analyzeCustom: \_ _ -> Nothing
      , foreignSemantics: jsForeignSemantics
      , traceIdents: Set.empty
      , onPrepareModule: \_ m -> pure m
      , onSkipModule: \_ _ -> pure Nothing
      , onCodegenModule: \_ _ backendMod _ -> liftEffect do
          prevCtors <- Ref.read ctorMetaRef
          prevArities <- Ref.read fnArityRef
          prevDicts <- Ref.read crossDictsRef
          let
            tastRes =
              if options.devMode then
                { module_: backendMod, privateNames: Set.empty, exportedDicts: Map.empty }
              else
                TastPass.optimizeModule prevDicts backendMod
            optMod = tastRes.module_
            modCtors = extractModuleCtors optMod
            nextCtors = Map.union modCtors prevCtors
          Ref.write nextCtors ctorMetaRef
          when (not (Map.isEmpty tastRes.exportedDicts)) $
            Ref.write (Map.union tastRes.exportedDicts prevDicts) crossDictsRef
          let
            cgRes = codegenModule (codegenOpts { privateNames = tastRes.privateNames }) nextCtors
              prevArities
              verifiedContracts
              optMod
            jsMod = cgRes.jsModule
            ModuleName mnStr = jsMod.name
            mbForeign = Map.lookup jsMod.name foreignMap
          Ref.write (Map.union cgRes.arities prevArities) fnArityRef
          when jsMod.usesRuntime $
            Ref.modify_ (Set.union jsMod.runtimeHelpers) runtimeHelpersRef
          when emitBundle $
            Ref.modify_ (\arr -> Array.snoc arr { jsModule: jsMod, foreignSource: mbForeign })
              bundleInputsRef
          when emitModular do
            let modDir = joinPath options.outputDir mnStr
            for_ mbForeign \fSrc ->
              mkdirAndWriteIfChanged modDir (joinPath modDir "foreign.js") fSrc
            mkdirAndWriteIfChanged modDir (joinPath modDir "index.js") (printModule jsMod)
      }
  Metrics.measureDetailed options.quiet options.verbose "optimize + emit" \_ ->
    buildModulesWithObservationAndProfile profile Nothing (\_ _ _ -> pure unit) buildOpts
      selectedModules
  liftEffect do
    helpers <- Ref.read runtimeHelpersRef
    when (emitModular && not (Set.isEmpty helpers)) do
      mkdirAndWriteIfChanged options.outputDir (joinPath options.outputDir RN.runtimeModuleFile)
        (printRuntime helpers)
    when emitModular do
      for_ targetMains \mn -> do
        let modDir = joinPath options.outputDir mn
        mkdirAndWriteIfChanged modDir (joinPath modDir "main.mjs") (printEntrypoint mn)
    when emitBundle do
      bundleInputs <- Ref.read bundleInputsRef
      for_ targetMains \mn -> do
        let modDir = joinPath options.outputDir mn
        mkdirAndWriteIfChanged modDir (joinPath modDir "main.bundle.mjs")
          (printBundle (ModuleName mn) bundleInputs)
