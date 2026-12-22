-- | Parallel & incremental build driver backed by PBO's parallel builder,
-- | DAG-aware codegen workers, and observation-driven modular disk cache v2.
module Main.Generate
  ( GenerateConfig
  , generate
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldM, foldl, for_)
import Data.List (List(..))
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, isJust, maybe)
import Data.Newtype (unwrap)
import Data.Set (Set)
import Data.Set as Set
import Data.String as String
import Data.String.Pattern (Pattern(..))
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff, attempt, runAff_, throwError)
import Effect.Class (liftEffect)
import Effect.Exception (error, message, throwException)
import Effect.Ref as Ref
import Main.Options (EmissionMode(..), Options)
import Purjs.Build.CacheBin as Bin
import Purjs.Build.CacheWire
  ( EncodedImplSection
  , ReadArity
  , ReadOwnerHash
  , ctorsToRecords
  , encodeAndHashImplSection
  , encodeFnConv
  , hashCtorRecords
  )
import Purjs.Build.FileEmission (mkdirAndWriteIfChanged)
import Purjs.Build.Metrics as Metrics
import Purjs.Build.ModuleCache as ModuleCache
import Purjs.Build.Parallel as Parallel
import Purjs.Build.Profile as Profile
import Purjs.CodeGen.Convert
  ( CtorMetaMap
  , FnArityMap
  , FnConv(..)
  , codegenModule
  , defaultCodegenOptions
  , extractModuleCtors
  )
import Purjs.CodeGen.Foreign (jsForeignSemantics)
import Purjs.Foreign.PureFfi (PureFfiMap)
import Purjs.Frontend.Path (joinPath)
import Purjs.Printer
  ( BundleBlock
  , printBundleFromBlocks
  , printEntrypoint
  , printModule
  , printModuleWithSourceMap
  , printRuntime
  , processBundleModule
  )
import Purjs.RuntimeNames as RN
import Purjs.SourceMap as SourceMap
import Purjs.TastPass.Pipeline as TastPass
import Purjs.TastPass.StaticSpec.Support (StaticDicts)
import PureScript.Backend.Optimizer.Builder
  ( BuildEnv
  , BuildOptions
  , JobScheduler
  , buildModulesParallelWithBindingLookupAndProfile
  )
import PureScript.Backend.Optimizer.Convert (BackendModule, OptimizationSteps)
import PureScript.Backend.Optimizer.CoreFn
  ( Ann
  , Ident(..)
  , Module(..)
  , ModuleName(..)
  , Qualified(..)
  , importName
  )
import PureScript.Backend.Optimizer.Observation as Observation
import PureScript.Backend.Optimizer.Semantics (InlineDirectiveMap, OptimizationProfile(..))

type GenerateConfig =
  { profile :: Profile.Profile
  , options :: Options
  , jobs :: Int
  , directives :: InlineDirectiveMap
  , directivesHash :: String
  , foreignMap :: Map ModuleName String
  , verifiedContracts :: Set ModuleName
  , pureFfiRules :: PureFfiMap
  , pureFfiHash :: String
  , digests :: Map String String
  , cacheable :: Boolean
  , targetMains :: Array String
  , prepareFresh :: Module Ann -> Aff (Module Ann)
  , materializeAll :: List (Module Ann) -> Aff (List (Module Ann))
  , modules :: List (Module Ann)
  }

type ModuleOutcome =
  { name :: String
  , runtimeHelpers :: Set String
  , bundleBlock :: Maybe BundleBlock
  , freshSave :: Maybe ModuleCache.FreshSaveInput
  }

data PendingItem
  = PendingRestored ModuleCache.LoadedEntry
  | PendingFresh (Parallel.Future ModuleOutcome)

generate :: GenerateConfig -> Aff Unit
generate cfg = do
  let
    opts = cfg.options
    emitModular = opts.emission /= EmitBundleOnly
    emitBundle = opts.emission /= EmitModular
    detailed = opts.verbose || opts.profileBuild
  Metrics.measureDetailed opts.quiet detailed "optimize + emit" \_ ->
    if opts.noCache || not cfg.cacheable then do
      matModules <- cfg.materializeAll cfg.modules
      generateUncached (cfg { modules = matModules }) emitModular emitBundle
    else do
      mbSession <- liftEffect $ Profile.measureEffect cfg.profile "cache.plan" "" do
        let
          modArr = Array.fromFoldable cfg.modules
          indexByName = Map.fromFoldable $
            Array.mapWithIndex (\i (Module m) -> Tuple (unwrap m.name) i) modArr
          moduleInputs = Array.mapWithIndex (toModuleInput indexByName) modArr
          cacheCtx =
            { purjsVersion: "0.1.0"
            , outputDir: opts.outputDir
            , emitModular
            , emitBundle
            , sourceMaps: opts.sourceMaps
            , rewriteLimit: opts.rewriteLimit
            , devMode: opts.devMode
            , directivesHash: cfg.directivesHash
            , baseDirectives: cfg.directives
            , verifiedContracts: cfg.verifiedContracts
            , pureFfiHash: cfg.pureFfiHash
            }
        ModuleCache.prepareCacheSession cacheCtx moduleInputs
      case mbSession of
        Just session -> do
          generateCached cfg session emitModular emitBundle
          when (not opts.quiet && detailed) $ liftEffect session.report
        Nothing -> do
          matModules <- cfg.materializeAll cfg.modules
          generateUncached (cfg { modules = matModules }) emitModular emitBundle
  where
  toModuleInput indexByName i (Module m) =
    let
      name = unwrap m.name
      mbForeign = Map.lookup m.name cfg.foreignMap
      deps = Array.filter
        (\d -> d /= name && maybe false (_ < i) (Map.lookup d indexByName))
        (map (unwrap <<< importName) m.imports)
    in
      { name
      , coreFnDigest: fromMaybe "" (Map.lookup name cfg.digests)
      , foreignSha: maybe "" Bin.sha256Utf8 mbForeign
      , hasForeign: isJust mbForeign
      , dependencies: deps
      }

-- ===========================================================================
-- Cached parallel & incremental build driver (v2 with early cutoff)
-- ===========================================================================

generateCached
  :: GenerateConfig -> ModuleCache.CacheSession -> Boolean -> Boolean -> Aff Unit
generateCached cfg session emitModular emitBundle =
  go (Array.length session.orderedNames + 1)
  where
  go retriesLeft = do
    res <- attempt (runCachedAttempt cfg session emitModular emitBundle)
    case res of
      Right _ -> pure unit
      Left err
        | retriesLeft > 0
            && String.contains (Pattern ModuleCache.cacheCorruptMarker) (message err) ->
            go (retriesLeft - 1)
        | otherwise -> throwError err

runCachedAttempt
  :: GenerateConfig -> ModuleCache.CacheSession -> Boolean -> Boolean -> Aff Unit
runCachedAttempt cfg session emitModular emitBundle = do
  let
    jobs = max 1 cfg.jobs
    optProfile = if cfg.options.devMode then Dev else Release
  preloaded <- liftEffect $
    Profile.measureEffect cfg.profile "cache.load" "" (ModuleCache.preloadBuild jobs session)
  let hasCandidates = not (Map.isEmpty preloaded.candidates)
  pboPool <- liftEffect $ Parallel.newJobPool jobs
  trPool <- liftEffect $ Parallel.newJobPool jobs
  trMap <- liftEffect Parallel.newFutureMap
  cgFutures <- liftEffect Bin.newOwnerStore
  pendingRef <- liftEffect $ Ref.new Nil
  readsRef <- liftEffect $ Ref.new (Map.empty :: Map String Observation.Reads)
  let
    scheduler = makeCachedScheduler cfg session preloaded hasCandidates emitModular emitBundle
      pboPool
      trMap
      cgFutures
    observer =
      { onSkipModule: \buildEnv (Module m) view ->
          liftEffect $ ModuleCache.validateCandidate session preloaded buildEnv.moduleIndex m.name
            view
      , onReads: \_ (Module m) reads ->
          liftEffect $ Ref.modify_ (Map.insert (unwrap m.name) reads) readsRef
      }
    onReuse _ _ backendMod = liftEffect do
      let name = unwrap backendMod.name
      Profile.restoredModule cfg.profile name
      case Map.lookup name preloaded.loaded of
        Just entry -> Ref.modify_ (Cons (PendingRestored entry)) pendingRef
        Nothing -> throwException (error ("Missing module cache entry for " <> name))
    onCodegen buildEnv coreFnMod backendMod _ = liftEffect do
      let modNameStr = unwrap backendMod.name
      fut <- Parallel.takeOrSpawnFuture trPool trMap buildEnv.moduleIndex \_ ->
        translateAndEmit
          { cfg
          , session: Just session
          , preloaded: Just preloaded
          , ownerExports: preloaded.ownerExports
          , cgFutures
          , indexByName: session.indexByName
          , curIdx: buildEnv.moduleIndex
          , emitModular
          , emitBundle
          , coreFnMod
          , backendMod
          , preEncodedImpl: Nothing
          , publishForEarlyCutoff: hasCandidates
          }
      Bin.putOwner cgFutures modNameStr fut
      Ref.modify_ (Cons (PendingFresh fut)) pendingRef
  buildModulesParallelWithBindingLookupAndProfile
    optProfile
    Nothing
    preloaded.restoredHeaders
    preloaded.schedulingHints
    cfg.prepareFresh
    (Just (ModuleCache.loadCachedImpls session preloaded))
    (Just observer)
    onReuse
    { jobs, scheduler, onStats: Nothing }
    (makeBuildOptions cfg onCodegen)
    cfg.modules
  liftEffect do
    pending <- Array.reverse <<< Array.fromFoldable <$> Ref.read pendingRef
    readsMap <- Ref.read readsRef
    outcomes <- Parallel.parMapEffect jobs
      (finalizeCachedItem cfg session preloaded emitModular emitBundle readsMap)
      pending
    emitSharedOutputs cfg emitModular emitBundle outcomes
    let
      freshInputs = Array.mapMaybe _.freshSave outcomes
      misses = Array.length freshInputs
      hits = Array.length outcomes - misses
    stores <- Profile.measureEffect cfg.profile "cache.store" "" do
      n <-
        if Array.null freshInputs then pure 0
        else ModuleCache.storeFreshModules jobs session preloaded freshInputs
      ModuleCache.flushCacheIndex session preloaded
      pure n
    session.recordSummary { hits, misses, stores }

makeCachedScheduler
  :: GenerateConfig
  -> ModuleCache.CacheSession
  -> ModuleCache.PreloadedBuild
  -> Boolean
  -> Boolean
  -> Boolean
  -> Parallel.JobPool
  -> Parallel.FutureMap ModuleOutcome
  -> Bin.OwnerStore (Parallel.Future ModuleOutcome)
  -> JobScheduler Aff
makeCachedScheduler
  cfg
  session
  preloaded
  hasCandidates
  emitModular
  emitBundle
  pboPool
  trMap
  cgFutures =
  { fork: \task -> liftEffect $ Parallel.forkRaw pboPool $ runAff_
      ( case _ of
          Left err -> Parallel.failJob pboPool (message err)
          Right job -> do
            when (Profile.enabled cfg.profile && not job.cached) $
              Profile.recordOptimization cfg.profile (unwrap job.backendMod.name) job.attemptMillis
            when (hasCandidates && not job.cached && Set.isEmpty job.pendingDeps) do
              mbOutcome <- tryEagerTranslateAndPublish cfg session preloaded emitModular emitBundle
                cgFutures
                job.index
                job.coreFnModule
                job.backendMod
              case mbOutcome of
                Just outcome -> do
                  fut <- Parallel.resolvedFuture outcome
                  Parallel.putFuture trMap job.index fut
                Nothing -> pure unit
            Parallel.completeJob pboPool job
      )
      (task unit)
  , await: liftEffect $ Parallel.awaitJob pboPool
  }

-- | When downstream cached candidates exist, eagerly compute `implHashes`,
-- | `dictHashes`, `ctorsHash`, and `arities` BEFORE `completeJob` if all earlier
-- | codegen predecessors are already published, unlocking immediate early cutoff.
tryEagerTranslateAndPublish
  :: GenerateConfig
  -> ModuleCache.CacheSession
  -> ModuleCache.PreloadedBuild
  -> Boolean
  -> Boolean
  -> Bin.OwnerStore (Parallel.Future ModuleOutcome)
  -> Int
  -> Module Ann
  -> BackendModule
  -> Effect (Maybe ModuleOutcome)
tryEagerTranslateAndPublish
  cfg
  session
  preloaded
  emitModular
  emitBundle
  cgFutures
  curIdx
  coreFnMod
  backendMod = do
  let
    preRefs = ModuleCache.collectExternalRefs backendMod.name backendMod
    needed = earlierNames session.indexByName curIdx
      (map unwrap (Set.toUnfoldable preRefs.mods) <> [ "Control.Monad.Rec.Class" ])
  allReady <- allOwnersReady preloaded.ownerExports needed
  if not allReady then pure Nothing
  else do
    outcome <- translateAndEmit
      { cfg
      , session: Just session
      , preloaded: Just preloaded
      , ownerExports: preloaded.ownerExports
      , cgFutures
      , indexByName: session.indexByName
      , curIdx
      , emitModular
      , emitBundle
      , coreFnMod
      , backendMod
      , preEncodedImpl: Nothing
      , publishForEarlyCutoff: true
      }
    pure (Just outcome)

allOwnersReady :: Bin.OwnerStore ModuleCache.OwnerExports -> Array String -> Effect Boolean
allOwnersReady store names = foldM check true names
  where
  check false _ = pure false
  check true n = isJust <$> Bin.getOwner store n

finalizeCachedItem
  :: GenerateConfig
  -> ModuleCache.CacheSession
  -> ModuleCache.PreloadedBuild
  -> Boolean
  -> Boolean
  -> Map String Observation.Reads
  -> PendingItem
  -> Effect ModuleOutcome
finalizeCachedItem cfg session preloaded emitModular emitBundle readsMap = case _ of
  PendingRestored entry ->
    if emitModular && not emitBundle && entry.diskOk then
      pure
        { name: entry.name
        , runtimeHelpers: Set.fromFoldable entry.meta.runtimeHelpers
        , bundleBlock: Nothing
        , freshSave: Nothing
        }
    else do
      cachedJs <- ModuleCache.loadCachedJsOrFail session entry
      when emitModular do
        let modDir = joinPath cfg.options.outputDir entry.name
        case cachedJs.modularJs of
          Just code -> do
            let
              sha =
                if entry.meta.modularSha /= "" then entry.meta.modularSha else Bin.sha256Utf8 code
            Profile.measureEffect cfg.profile "js.write" entry.name do
              mkdirAndWriteIfChanged modDir (joinPath modDir "index.js") code
              ModuleCache.recordDiskStat session preloaded (entry.name <> "/index.js") sha
          Nothing -> throwException (error ("Incomplete cached JS for " <> entry.name))
        when cfg.options.sourceMaps case cachedJs.sourceMap of
          Just sm -> do
            let
              sha =
                if entry.meta.sourceMapSha /= "" then entry.meta.sourceMapSha else Bin.sha256Utf8 sm
            mkdirAndWriteIfChanged modDir (joinPath modDir "index.js.map") sm
            ModuleCache.recordDiskStat session preloaded (entry.name <> "/index.js.map") sha
          Nothing -> throwException (error ("Incomplete cached source map for " <> entry.name))
        for_ (Map.lookup (ModuleName entry.name) cfg.foreignMap) \fSrc -> do
          let
            sha = if entry.meta.foreignSha /= "" then entry.meta.foreignSha else Bin.sha256Utf8 fSrc
          mkdirAndWriteIfChanged modDir (joinPath modDir "foreign.js") fSrc
          ModuleCache.recordDiskStat session preloaded (entry.name <> "/foreign.js") sha
      when (emitBundle && not (isJust cachedJs.bundleBlock)) $
        throwException (error ("Incomplete cached bundle block for " <> entry.name))
      pure
        { name: entry.name
        , runtimeHelpers: Set.fromFoldable entry.meta.runtimeHelpers
        , bundleBlock: cachedJs.bundleBlock
        , freshSave: Nothing
        }
  PendingFresh fut -> do
    outcome <- Parallel.awaitFuture fut
    let
      updatedFresh = map (\fs -> fs { reads = Map.lookup outcome.name readsMap }) outcome.freshSave
    pure (outcome { freshSave = updatedFresh })

-- ===========================================================================
-- Uncached parallel build driver (`--no-cache`)
-- ===========================================================================

generateUncached :: GenerateConfig -> Boolean -> Boolean -> Aff Unit
generateUncached cfg emitModular emitBundle = do
  let
    jobs = max 1 cfg.jobs
    optProfile = if cfg.options.devMode then Dev else Release
    modArr = Array.fromFoldable cfg.modules
    indexByName = Map.fromFoldable $
      Array.mapWithIndex (\i (Module m) -> Tuple (unwrap m.name) i) modArr
  pboPool <- liftEffect $ Parallel.newJobPool jobs
  trPool <- liftEffect $ Parallel.newJobPool jobs
  ownerExports <- liftEffect Bin.newOwnerStore
  cgFutures <- liftEffect Bin.newOwnerStore
  pendingRef <- liftEffect $ Ref.new Nil
  let
    scheduler :: JobScheduler Aff
    scheduler =
      { fork: \task -> liftEffect $ Parallel.forkRaw pboPool $ runAff_
          ( case _ of
              Left err -> Parallel.failJob pboPool (message err)
              Right job -> do
                when (Profile.enabled cfg.profile && not job.cached) $
                  Profile.recordOptimization cfg.profile (unwrap job.backendMod.name)
                    job.attemptMillis
                Parallel.completeJob pboPool job
          )
          (task unit)
      , await: liftEffect $ Parallel.awaitJob pboPool
      }
    onCodegen buildEnv coreFnMod backendMod _ = liftEffect do
      let modNameStr = unwrap backendMod.name
      fut <- Parallel.spawnFuture trPool \_ ->
        translateAndEmit
          { cfg
          , session: Nothing
          , preloaded: Nothing
          , ownerExports
          , cgFutures
          , indexByName
          , curIdx: buildEnv.moduleIndex
          , emitModular
          , emitBundle
          , coreFnMod
          , backendMod
          , preEncodedImpl: Nothing
          , publishForEarlyCutoff: false
          }
      Bin.putOwner cgFutures modNameStr fut
      Ref.modify_ (Cons fut) pendingRef
  buildModulesParallelWithBindingLookupAndProfile
    optProfile
    Nothing
    Map.empty
    Map.empty
    pure
    Nothing
    Nothing
    (\_ _ _ -> pure unit)
    { jobs, scheduler, onStats: Nothing }
    (makeBuildOptions cfg onCodegen)
    cfg.modules
  liftEffect do
    futs <- Array.reverse <<< Array.fromFoldable <$> Ref.read pendingRef
    outcomes <- Parallel.parMapEffect jobs Parallel.awaitFuture futs
    emitSharedOutputs cfg emitModular emitBundle outcomes

-- ===========================================================================
-- Shared per-module DAG-aware TAST + codegen + print + write worker
-- ===========================================================================

type TranslateArgs =
  { cfg :: GenerateConfig
  , session :: Maybe ModuleCache.CacheSession
  , preloaded :: Maybe ModuleCache.PreloadedBuild
  , ownerExports :: Bin.OwnerStore ModuleCache.OwnerExports
  , cgFutures :: Bin.OwnerStore (Parallel.Future ModuleOutcome)
  , indexByName :: Map String Int
  , curIdx :: Int
  , emitModular :: Boolean
  , emitBundle :: Boolean
  , coreFnMod :: Module Ann
  , backendMod :: BackendModule
  , preEncodedImpl :: Maybe EncodedImplSection
  , publishForEarlyCutoff :: Boolean
  }

translateAndEmit :: TranslateArgs -> Effect ModuleOutcome
translateAndEmit args = do
  let
    opts = args.cfg.options
    modName = args.backendMod.name
    modNameStr = unwrap modName
    preRefs = ModuleCache.collectExternalRefs modName args.backendMod
  { tastRes, dictReadTargets } <-
    if opts.devMode then
      pure
        { tastRes:
            { module_: args.backendMod
            , privateNames: Set.empty
            , exportedDicts: Map.empty
            }
        , dictReadTargets: []
        }
    else do
      { dicts, dictTargets } <- collectCrossDicts args modName preRefs
      preArities <- collectPureArities args
        (earlierNames args.indexByName args.curIdx (map unwrap (Set.toUnfoldable preRefs.mods)))
      tastRes <- Profile.measurePure args.cfg.profile "tast" modNameStr \_ ->
        TastPass.optimizeModule args.cfg.pureFfiRules preArities dicts args.backendMod
      pure { tastRes, dictReadTargets: dictTargets }
  let
    optMod = tastRes.module_
    postRefs =
      if opts.devMode then preRefs
      else ModuleCache.collectExternalRefs modName optMod
    neededOwnerNames = earlierNames args.indexByName args.curIdx
      ( map unwrap (Set.toUnfoldable (Set.union preRefs.mods postRefs.mods)) <>
          [ "Control.Monad.Rec.Class" ]
      )
  { localCtors, localArities, readCtors } <-
    collectCtorsAndArities args neededOwnerNames
  let
    codegenOpts = defaultCodegenOptions
      { devMode = opts.devMode
      , privateNames = tastRes.privateNames
      }
  cgRes <- Profile.measurePure args.cfg.profile "translate" modNameStr \_ ->
    codegenModule codegenOpts localCtors localArities args.cfg.verifiedContracts optMod
  let
    modCtors = extractModuleCtors optMod
    ctorRecs = ctorsToRecords modCtors
    ctorsHash = hashCtorRecords ctorRecs
    aritiesInt = Map.fromFoldable $
      map (\(Tuple (Qualified _ (Ident k)) conv) -> Tuple k (encodeFnConv conv))
        (Map.toUnfoldable cgRes.arities :: Array _)
  Bin.putOwner args.ownerExports modNameStr
    { ctors: modCtors
    , ctorsHash
    , arities: cgRes.arities
    , hasDicts: not (Map.isEmpty tastRes.exportedDicts)
    , loadDicts: pure tastRes.exportedDicts
    }
  for_ args.preloaded \pre -> do
    ModuleCache.publishOwnerCtorsHash pre.live modNameStr ctorsHash
    ModuleCache.publishOwnerArities pre.live modNameStr aritiesInt
  let
    jsMod = cgRes.jsModule
    mbForeign = Map.lookup modName args.cfg.foreignMap
    foreignSha = maybe "" Bin.sha256Utf8 mbForeign
  rendered <- Profile.measurePure args.cfg.profile "print" modNameStr \_ ->
    let
      modPair =
        if not args.emitModular then { code: Nothing, sourceMap: Nothing }
        else if opts.sourceMaps then
          let
            Module coreM = args.coreFnMod
            sourceFile = SourceMap.relativeSourcePath opts.outputDir modNameStr coreM.path
            bindingSpans = SourceMap.extractBindingSpans args.coreFnMod
            res = printModuleWithSourceMap { sourceFile, bindingSpans } jsMod
          in
            { code: Just res.code, sourceMap: Just res.sourceMap }
        else
          { code: Just (printModule jsMod), sourceMap: Nothing }
      bundleBlock =
        if args.emitBundle then
          Just (processBundleModule { jsModule: jsMod, foreignSource: mbForeign })
        else
          Nothing
    in
      { modularJs: modPair.code, sourceMap: modPair.sourceMap, bundleBlock }
  let
    modularSha = maybe "" Bin.sha256Utf8 rendered.modularJs
    sourceMapSha = maybe "" Bin.sha256Utf8 rendered.sourceMap
  when args.emitModular do
    let modDir = joinPath opts.outputDir modNameStr
    Profile.measureEffect args.cfg.profile "js.write" modNameStr do
      for_ mbForeign \fSrc -> do
        mkdirAndWriteIfChanged modDir (joinPath modDir "foreign.js") fSrc
        recordStatIfCached args (modNameStr <> "/foreign.js") foreignSha
      for_ rendered.modularJs \code -> do
        mkdirAndWriteIfChanged modDir (joinPath modDir "index.js") code
        recordStatIfCached args (modNameStr <> "/index.js") modularSha
      for_ rendered.sourceMap \sm -> do
        mkdirAndWriteIfChanged modDir (joinPath modDir "index.js.map") sm
        recordStatIfCached args (modNameStr <> "/index.js.map") sourceMapSha
  encodedImpl <- case args.preEncodedImpl of
    Just pre -> pure (Just pre)
    Nothing -> case args.preloaded of
      Just pre | args.publishForEarlyCutoff -> do
        enc <- encodeAndHashImplSection args.backendMod.implementations tastRes.exportedDicts
        ModuleCache.publishOwnerImplHashes pre.live modNameStr enc.implHashes
        ModuleCache.publishOwnerDictHashes pre.live modNameStr enc.dictHashes
        ModuleCache.markOwnerPublished pre.live modNameStr
        pure (Just enc)
      _ -> pure Nothing
  let
    readArities :: Array ReadArity
    readArities = Array.mapMaybe
      ( \q@(Qualified mbMod (Ident key)) -> case mbMod of
          Just (ModuleName owner)
            | owner /= modNameStr && maybe false (_ < args.curIdx)
                (Map.lookup owner args.indexByName) ->
                Just { owner, key, expected: encodeFnConv <$> Map.lookup q localArities }
          _ -> Nothing
      )
      (Set.toUnfoldable (Set.union preRefs.vars postRefs.vars) :: Array _)
    freshSave =
      case args.session of
        Nothing -> Nothing
        Just _ -> Just
          { name: modNameStr
          , backend: args.backendMod
          , ctors: modCtors
          , arities: cgRes.arities
          , exportedDicts: tastRes.exportedDicts
          , runtimeHelpers: Set.toUnfoldable jsMod.runtimeHelpers
          , hasForeign: isJust mbForeign
          , foreignSha
          , modularJs: rendered.modularJs
          , modularSha
          , sourceMap: rendered.sourceMap
          , sourceMapSha
          , bundleBlock: rendered.bundleBlock
          , encodedImpl
          , reads: Nothing
          , readArities
          , readCtors
          , dictReadTargets
          }
  pure
    { name: modNameStr
    , runtimeHelpers: jsMod.runtimeHelpers
    , bundleBlock: rendered.bundleBlock
    , freshSave
    }

recordStatIfCached :: TranslateArgs -> String -> String -> Effect Unit
recordStatIfCached args relPath sha = case args.session, args.preloaded of
  Just session, Just preloaded -> ModuleCache.recordDiskStat session preloaded relPath sha
  _, _ -> pure unit

awaitOwnerExports :: TranslateArgs -> String -> Effect (Maybe ModuleCache.OwnerExports)
awaitOwnerExports args ownerName =
  Bin.getOwner args.ownerExports ownerName >>= case _ of
    Just exp -> pure (Just exp)
    Nothing ->
      Bin.getOwner args.cgFutures ownerName >>= case _ of
        Nothing -> pure Nothing
        Just fut -> do
          void (Parallel.awaitFuture fut)
          Bin.getOwner args.ownerExports ownerName

collectCrossDicts
  :: TranslateArgs
  -> ModuleName
  -> { mods :: Set ModuleName, vars :: Set (Qualified Ident) }
  -> Effect { dicts :: StaticDicts, dictTargets :: Array (Qualified Ident) }
collectCrossDicts args ownMod preRefs = do
  let
    initialVars = Set.toUnfoldable (Set.filter isEarlierQual preRefs.vars)
  go Set.empty Map.empty initialVars Map.empty
  where
  isEarlierQual (Qualified (Just (ModuleName owner)) _) =
    maybe false (_ < args.curIdx) (Map.lookup owner args.indexByName)
  isEarlierQual _ = false

  loadOwnerDicts owner loadedOwners = case Map.lookup owner loadedOwners of
    Just dicts -> pure (Tuple dicts loadedOwners)
    Nothing -> do
      mbExp <- awaitOwnerExports args owner
      dicts <- case mbExp of
        Just exp | exp.hasDicts -> exp.loadDicts
        _ -> pure Map.empty
      pure (Tuple dicts (Map.insert owner dicts loadedOwners))

  go visitedVars loadedOwners queue reachable = case Array.uncons queue of
    Nothing -> pure { dicts: reachable, dictTargets: Set.toUnfoldable visitedVars }
    Just { head: q@(Qualified (Just (ModuleName owner)) _), tail }
      | Set.member q visitedVars -> go visitedVars loadedOwners tail reachable
      | otherwise -> do
          let visitedVars' = Set.insert q visitedVars
          Tuple ownerDicts loadedOwners' <- loadOwnerDicts owner loadedOwners
          case Map.lookup q ownerDicts of
            Nothing -> go visitedVars' loadedOwners' tail reachable
            Just dict -> do
              let
                reachable' = Map.insert q dict reachable
                extraVars = Array.filter
                  (\v -> isEarlierQual v && not (Set.member v visitedVars'))
                  (Set.toUnfoldable (ModuleCache.collectSingleDictExternalVars ownMod dict))
              go visitedVars' loadedOwners' (tail <> extraVars) reachable'
    Just { head: _, tail } -> go visitedVars loadedOwners tail reachable

collectPureArities :: TranslateArgs -> Array String -> Effect (Map (Qualified Ident) Int)
collectPureArities args owners =
  foldM step Map.empty owners
  where
  step acc ownerName =
    awaitOwnerExports args ownerName >>= case _ of
      Nothing -> pure acc
      Just exp ->
        pure $ Map.union
          ( map
              ( case _ of
                  FnPureUncurried n -> n
                  FnEffectDirect n -> n + 1
              )
              exp.arities
          )
          acc

collectCtorsAndArities
  :: TranslateArgs
  -> Array String
  -> Effect
       { localCtors :: CtorMetaMap
       , localArities :: FnArityMap
       , readCtors :: Array ReadOwnerHash
       }
collectCtorsAndArities args owners =
  foldM step { localCtors: Map.empty, localArities: Map.empty, readCtors: [] } owners
  where
  step acc ownerName =
    awaitOwnerExports args ownerName >>= case _ of
      Nothing -> pure acc
      Just exp ->
        pure
          { localCtors: Map.union exp.ctors acc.localCtors
          , localArities: Map.union exp.arities acc.localArities
          , readCtors: Array.snoc acc.readCtors { owner: ownerName, expectedHash: exp.ctorsHash }
          }

earlierNames :: Map String Int -> Int -> Array String -> Array String
earlierNames indexByName curIdx names =
  Array.nub $ Array.filter (\n -> maybe false (_ < curIdx) (Map.lookup n indexByName)) names

emitSharedOutputs
  :: GenerateConfig -> Boolean -> Boolean -> Array ModuleOutcome -> Effect Unit
emitSharedOutputs cfg emitModular emitBundle outcomes = do
  let
    allHelpers = foldl (\acc o -> Set.union acc o.runtimeHelpers) Set.empty outcomes
  when (emitModular && not (Set.isEmpty allHelpers)) do
    mkdirAndWriteIfChanged cfg.options.outputDir
      (joinPath cfg.options.outputDir RN.runtimeModuleFile)
      (printRuntime allHelpers)
  when emitModular do
    for_ cfg.targetMains \mn -> do
      let modDir = joinPath cfg.options.outputDir mn
      mkdirAndWriteIfChanged modDir (joinPath modDir "main.mjs") (printEntrypoint mn)
  when emitBundle do
    let blocks = Array.mapMaybe _.bundleBlock outcomes
    Profile.measureEffect cfg.profile "bundle" "" do
      for_ cfg.targetMains \mn -> do
        let modDir = joinPath cfg.options.outputDir mn
        mkdirAndWriteIfChanged modDir (joinPath modDir "main.bundle.mjs")
          (printBundleFromBlocks (ModuleName mn) blocks)

makeBuildOptions
  :: GenerateConfig
  -> (BuildEnv -> Module Ann -> BackendModule -> OptimizationSteps -> Aff Unit)
  -> BuildOptions Aff
makeBuildOptions cfg onCodegenModule =
  { directives: cfg.directives
  , rewriteLimit: cfg.options.rewriteLimit
  , analyzeCustom: \_ _ -> Nothing
  , foreignSemantics: jsForeignSemantics
  , traceIdents: Set.empty
  , onPrepareModule: \_ m -> pure m
  , onSkipModule: \_ _ -> pure Nothing
  , onCodegenModule
  }
