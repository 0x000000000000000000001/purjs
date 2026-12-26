-- | Fast pure-`Effect` `mu` frontend runner for `--dev` direct codegen.
-- | Skips `SourceUsage`, `CoreFn.Optimize`, expression type annotation
-- | conversion, and `MuBridge` completely while preserving exact typechecking,
-- | diagnostics, fast-scope caching, and on-demand cache materialization.
module Purjs.Frontend.DevCompile
  ( DevFrontendResult
  , runMuFrontendDevDirect
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set as Set
import Effect (Effect)
import Effect.Console as Console
import Effect.Ref as Ref
import Mu.Api as Mu
import Mu.CoreFn.Types as MuCore
import Mu.Module.Interface (ModuleInterface)
import Purjs.Frontend.MuHost as Host
import Purjs.Frontend.Scope
  ( FrontendConfig
  , SpagoProject
  , baseCompileOptions
  , buildScopePaths
  , compileWithFastScopeEffect
  , reportCompileResultEffect
  , selectModuleEntries
  )

type DevFrontendResult =
  { orderedKeys :: Array String
  , moduleEntries :: Array Mu.ModuleManifestEntry
  , compiled :: Array Mu.CompiledModuleMem
  , interfaces :: Map MuCore.ModuleName ModuleInterface
  , materializeMuKeys :: Array String -> Effect (Either String (Array Mu.CompiledModuleMem))
  , warmCache :: Maybe Mu.WarmMuCache
  , spagoProject :: SpagoProject
  }

runMuFrontendDevDirect :: FrontendConfig -> Effect (Either String DevFrontendResult)
runMuFrontendDevDirect config = do
  let
    paths = buildScopePaths config
    muOpts = (baseCompileOptions config paths)
      { emitCoreFnJson = false
      , skipSourceUsage = true
      , skipCoreFnOpt = true
      , skipExprTypes = true
      }
  compileWithFastScopeEffect config paths muOpts >>= case _ of
    Left err -> pure (Left err)
    Right runCtx ->
      reportCompileResultEffect config runCtx.proj runCtx.muRes >>= case _ of
        Left err -> pure (Left err)
        Right res -> do
          targetEntries <- selectModuleEntries config res.moduleEntries
          let
            targetSet = Set.fromFoldable (map _.name targetEntries)
            targetOrderedKeys = Array.filter (\k -> Set.member k targetSet) res.orderedKeys
            targetCompiled = Array.filter (\m -> Set.member m.modKey targetSet) res.compiled
            reachablePaths = map _.path targetEntries
          when
            ( not config.noCache && config.spagoMode && Array.null config.sources
                && paths.scopeKey /= ""
                &&
                  ( not runCtx.usedFast || Array.length reachablePaths /= Array.length
                      runCtx.proj.files
                  )
            )
            ( void $
                Host.saveFastSpagoScope paths.fastScopePath paths.scopeKey "spago.yaml" "spago.lock"
                  config.spagoTest
                  paths.pkgNameStr
                  runCtx.proj.packageDirs
                  runCtx.proj.censorWarnings
                  reachablePaths
            )
          when (not config.quiet && config.verbose) do
            let
              totalCount = Array.length targetOrderedKeys
              cachedCount = Array.length
                (Array.filter (\k -> Set.member k targetSet) res.cachedKeys)
              compiledCount = totalCount - cachedCount
            Console.error
              ( "[purjs] mu: " <> show compiledCount <> " compiled, " <> show cachedCount
                  <> " cached ("
                  <> show totalCount
                  <> " total) [dev-direct]"
              )
          materializeMuKeys <- makeMuMaterializer muOpts
          pure $ Right
            { orderedKeys: targetOrderedKeys
            , moduleEntries: targetEntries
            , compiled: targetCompiled
            , interfaces: res.interfaces
            , materializeMuKeys
            , warmCache: res.warmCache
            , spagoProject: runCtx.proj
            }

makeMuMaterializer
  :: Mu.CompileOptions
  -> Effect (Array String -> Effect (Either String (Array Mu.CompiledModuleMem)))
makeMuMaterializer muOpts = do
  sessionRef <- Ref.new (Nothing :: Maybe Mu.CacheSession)
  pure \keys ->
    if Array.null keys then pure (Right [])
    else do
      eSess <- Ref.read sessionRef >>= case _ of
        Just s -> pure (Right s)
        Nothing -> Mu.openCacheSessionWithHost Host.muHost muOpts >>= case _ of
          Left err -> pure (Left err)
          Right s -> Ref.write (Just s) sessionRef *> pure (Right s)
      case eSess of
        Left err -> pure (Left err)
        Right sess -> Mu.materializeFromSessionWithHost Host.muHost sess keys Map.empty >>=
          case _ of
            Left errs ->
              pure
                ( Left
                    ("mu cache materialization failed: " <> show (Array.length errs) <> " error(s)")
                )
            Right res -> do
              Ref.write (Just res.session) sessionRef
              pure (Right res.modules)
