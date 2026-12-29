-- | Input discovery and lazy CoreFn loading for `Main` (embedded `mu` or `--from-corefn`).
module Main.Load
  ( useMuFrontend
  , loadInputs
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl, for_)
import Data.List (List)
import Data.List as List
import Data.Map as Map
import Data.Maybe (Maybe(..), isJust)
import Data.Newtype (unwrap)
import Data.Set (Set)
import Data.Set as Set
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff, throwError)
import Effect.Class (liftEffect)
import Effect.Exception (error)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Main.Options (Options)
import Purjs.Build.CoreFnInputs (LoadedInputs, loadCoreFnInputs)
import Purjs.Build.Metrics as Metrics
import Purjs.Build.Profile as Profile
import Purjs.Build.StubCache as StubCache
import Purjs.Foreign.JsFiles (newForeignScanCache)
import Purjs.Frontend.Compile
  ( FrontendConfig
  , LazyFrontendResult
  , runMuFrontend
  , runMuFrontendLazy
  )
import Purjs.Frontend.MuHost as Host
import Purjs.Frontend.Scope (DaemonWarmState)
import PureScript.Backend.Optimizer.CoreFn (Ann, Module(..))
import PureScript.Backend.Optimizer.CoreFn.Sort (sortModules)
import Purlog.Demand (ModuleFacts)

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
        , demandFacts: Map.empty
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
    stubsPath = options.outputDir <> "/.mu-cache/purjs-stubs-v2.bin"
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
    placeholderNames = Set.fromFoldable $ Array.mapMaybe
      (\(Tuple (Module m) isStub) -> if isStub then Just (unwrap m.name) else Nothing)
      built
    digests = Map.fromFoldable $ map (\e -> Tuple e.name e.digest) lazy.moduleEntries
    demandFacts = collectStubFacts updatedStubs built
    hooks = makeLazyHooks lazy placeholderNames
  pure
    { modules: sortModules (List.fromFoldable (map (\(Tuple m _) -> m) built))
    , digests
    , demandFacts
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

collectStubFacts
  :: Map.Map String StubCache.ModuleStub
  -> Array (Tuple (Module Ann) Boolean)
  -> Map.Map String ModuleFacts
collectStubFacts stubs = Map.fromFoldable <<< Array.mapMaybe \(Tuple (Module m) _) ->
  map (\s -> Tuple (unwrap m.name) (StubCache.stubToModuleFacts s))
    (Map.lookup (unwrap m.name) stubs)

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
