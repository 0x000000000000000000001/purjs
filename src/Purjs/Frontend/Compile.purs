-- | Discover, compile and lazily restore typed source modules for purjs.
module Purjs.Frontend.Compile
  ( module ReExport
  , FrontendResult
  , LazyFrontendResult
  , runMuFrontend
  , runMuFrontendLazy
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl)
import Data.List (List)
import Data.List as List
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff, throwError)
import Effect.Class (liftEffect)
import Effect.Console as Console
import Effect.Exception (error)
import Effect.Ref as Ref
import Mu.Api as Mu
import Purjs.Frontend.MuBridge (muModuleToCoreFn)
import Purjs.Frontend.MuHost as Host
import Purjs.Frontend.Scope (FrontendConfig) as ReExport
import Purjs.Frontend.Scope
  ( FrontendConfig
  , SpagoProject
  , baseCompileOptions
  , buildScopePaths
  , compileWithFastScopeEffect
  , reportCompileResultEffect
  , selectModuleEntries
  )
import PureScript.Backend.Optimizer.CoreFn (Ann, Module)
import PureScript.Backend.Optimizer.CoreFn.Sort (sortModules)

type FrontendResult =
  { modules :: List (Module Ann)
  , moduleEntries :: Array Mu.ModuleManifestEntry
  , warmCache :: Maybe Mu.WarmMuCache
  , spagoProject :: SpagoProject
  }

type LazyFrontendResult =
  { orderedKeys :: Array String
  , moduleEntries :: Array Mu.ModuleManifestEntry
  , compiledMap :: Map String (Module Ann)
  , materializeKeys :: Array String -> Aff (Map String (Module Ann))
  , materializeOne :: String -> Effect (Either String (Module Ann))
  , warmCache :: Maybe Mu.WarmMuCache
  , spagoProject :: SpagoProject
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
    , warmCache: lazy.warmCache
    , spagoProject: lazy.spagoProject
    }

-- | Run `mu` with fast-scope discovery and return compiled modules plus lazy
-- | on-demand materializers for cached modules (zero eager decoding on hits).
runMuFrontendLazy :: FrontendConfig -> Aff LazyFrontendResult
runMuFrontendLazy config = do
  let
    paths = buildScopePaths config
    muOpts = baseCompileOptions config paths
  runCtx <- liftEffect (compileWithFastScopeEffect config paths muOpts) >>= case _ of
    Left err -> throwError (error err)
    Right ctx -> pure ctx
  res <- liftEffect (reportCompileResultEffect config runCtx.proj runCtx.muRes) >>= case _ of
    Left err -> throwError (error err)
    Right r -> pure r
  targetEntries <- liftEffect (selectModuleEntries config res.moduleEntries)
  let
    targetSet = Set.fromFoldable (map _.name targetEntries)
    targetOrderedKeys = Array.filter (\k -> Set.member k targetSet) res.orderedKeys
    targetCompiled = Array.filter (\m -> Set.member m.modKey targetSet) res.compiled
    compiledMap = mergeConvertedModules Map.empty targetCompiled
    reachablePaths = map _.path targetEntries
  when
    ( not config.noCache && config.spagoMode && Array.null config.sources && paths.scopeKey /= ""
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
  let entryPaths = Map.fromFoldable (map (\e -> Tuple e.name e.path) targetEntries)
  mat <- liftEffect $ makeMaterializer muOpts entryPaths compiledMap
  pure
    { orderedKeys: targetOrderedKeys
    , moduleEntries: targetEntries
    , compiledMap
    , materializeKeys: mat.materializeKeys
    , materializeOne: mat.materializeOne
    , warmCache: res.warmCache
    , spagoProject: runCtx.proj
    }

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

mergeConvertedModules
  :: Map String (Module Ann) -> Array Mu.CompiledModuleMem -> Map String (Module Ann)
mergeConvertedModules initial modules =
  let
    pairs = Host.parMap (\m -> Tuple m.modKey (muModuleToCoreFn m.coreModule)) modules
  in
    foldl (\acc (Tuple key value) -> Map.insert key value acc) initial pairs
