-- | JS module printing, modular file emission, and cache payload assembly for
-- | `Main.Generate`.
module Main.Generate.Emit
  ( EmitEnv
  , ModuleOutcome
  , TranslatedModule
  , printAndWrite
  , emitSharedOutputs
  ) where

import Prelude

import Data.Foldable (foldl, for_)
import Data.Maybe (Maybe(..), isJust, maybe)
import Data.Array as Array
import Data.Set (Set)
import Data.Set as Set
import Effect (Effect)
import Main.Options (Options)
import Purjs.Build.CacheBin as Bin
import Purjs.Build.CacheWire (EncodedImplSection, ReadArity, ReadOwnerHash)
import Purjs.Build.CacheWire.IntSafe (IntSafeWire)
import Purjs.Build.FileEmission (mkdirAndWriteIfChanged, removeFileIfExists)
import Purjs.Build.ModuleCache as ModuleCache
import Purjs.Build.Profile as Profile
import Purjs.CodeGen.Convert (CtorMetaMap, FnArityMap)
import Purjs.Frontend.Path (joinPath)
import Purjs.JsAst (JsModule)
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
import Purjs.TastPass.StaticSpec.Support (StaticDicts)
import PureScript.Backend.Optimizer.Convert (BackendModule)
import PureScript.Backend.Optimizer.CoreFn (Ann, Ident, Module(..), ModuleName(..), Qualified)

type ModuleOutcome =
  { name :: String
  , runtimeHelpers :: Set String
  , bundleBlock :: Maybe BundleBlock
  , freshSave :: Maybe ModuleCache.FreshSaveInput
  }

type TranslatedModule =
  { modNameStr :: String
  , jsMod :: JsModule
  , modCtors :: CtorMetaMap
  , arities :: FnArityMap
  , intSafe :: IntSafeWire
  , exportedDicts :: StaticDicts
  , mbForeign :: Maybe String
  , foreignSha :: String
  , encodedImpl :: Maybe EncodedImplSection
  , readArities :: Array ReadArity
  , readCtors :: Array ReadOwnerHash
  , dictReadTargets :: Array (Qualified Ident)
  }

type EmitEnv =
  { profile :: Profile.Profile
  , options :: Options
  , session :: Maybe ModuleCache.CacheSession
  , preloaded :: Maybe ModuleCache.PreloadedBuild
  , emitModular :: Boolean
  , emitBundle :: Boolean
  , coreFnMod :: Module Ann
  , backendMod :: BackendModule
  }

printAndWrite :: EmitEnv -> TranslatedModule -> Effect ModuleOutcome
printAndWrite env tr = do
  rendered <- renderOutputs env tr
  let
    modularSha = maybe "" Bin.sha256Utf8 rendered.modularJs
    sourceMapSha = maybe "" Bin.sha256Utf8 rendered.sourceMap
  when env.emitModular $ writeModularFiles env tr rendered modularSha sourceMapSha
  let
    freshSave = case env.session of
      Nothing -> Nothing
      Just _ -> Just
        { name: tr.modNameStr
        , backend: env.backendMod
        , ctors: tr.modCtors
        , arities: tr.arities
        , intSafe: tr.intSafe
        , exportedDicts: tr.exportedDicts
        , runtimeHelpers: Set.toUnfoldable tr.jsMod.runtimeHelpers
        , hasForeign: isJust tr.mbForeign
        , foreignSha: tr.foreignSha
        , modularJs: rendered.modularJs
        , modularSha
        , sourceMap: rendered.sourceMap
        , sourceMapSha
        , bundleBlock: rendered.bundleBlock
        , encodedImpl: tr.encodedImpl
        , reads: Nothing
        , readArities: tr.readArities
        , readCtors: tr.readCtors
        , dictReadTargets: tr.dictReadTargets
        }
  pure
    { name: tr.modNameStr
    , runtimeHelpers: tr.jsMod.runtimeHelpers
    , bundleBlock: rendered.bundleBlock
    , freshSave
    }

renderOutputs
  :: EmitEnv
  -> TranslatedModule
  -> Effect
       { modularJs :: Maybe String, sourceMap :: Maybe String, bundleBlock :: Maybe BundleBlock }
renderOutputs env tr =
  Profile.measurePure env.profile "print" tr.modNameStr \_ ->
    let
      modPair =
        if not env.emitModular then { code: Nothing, sourceMap: Nothing }
        else if env.options.sourceMaps then
          let
            Module coreM = env.coreFnMod
            sourceFile = SourceMap.relativeSourcePath env.options.outputDir tr.modNameStr coreM.path
            bindingSpans = SourceMap.extractBindingSpans env.coreFnMod
            res = printModuleWithSourceMap { sourceFile, bindingSpans } tr.jsMod
          in
            { code: Just res.code, sourceMap: Just res.sourceMap }
        else { code: Just (printModule tr.jsMod), sourceMap: Nothing }
      bundleBlock =
        if env.emitBundle then
          Just (processBundleModule { jsModule: tr.jsMod, foreignSource: tr.mbForeign })
        else Nothing
    in
      { modularJs: modPair.code, sourceMap: modPair.sourceMap, bundleBlock }

writeModularFiles
  :: EmitEnv
  -> TranslatedModule
  -> { modularJs :: Maybe String, sourceMap :: Maybe String, bundleBlock :: Maybe BundleBlock }
  -> String
  -> String
  -> Effect Unit
writeModularFiles env tr rendered modularSha sourceMapSha = do
  let modDir = joinPath env.options.outputDir tr.modNameStr
  Profile.measureEffect env.profile "js.write" tr.modNameStr do
    for_ tr.mbForeign \fSrc -> do
      mkdirAndWriteIfChanged modDir (joinPath modDir "foreign.js") fSrc
      recordStat env (tr.modNameStr <> "/foreign.js") tr.foreignSha
    for_ rendered.modularJs \code -> do
      mkdirAndWriteIfChanged modDir (joinPath modDir "index.js") code
      recordStat env (tr.modNameStr <> "/index.js") modularSha
    for_ rendered.sourceMap \sm -> do
      mkdirAndWriteIfChanged modDir (joinPath modDir "index.js.map") sm
      recordStat env (tr.modNameStr <> "/index.js.map") sourceMapSha

recordStat :: EmitEnv -> String -> String -> Effect Unit
recordStat env relPath sha = case env.session, env.preloaded of
  Just session, Just preloaded -> ModuleCache.recordDiskStat session preloaded relPath sha
  _, _ -> pure unit

emitSharedOutputs
  :: Profile.Profile
  -> Options
  -> Array String
  -> Boolean
  -> Boolean
  -> Array ModuleOutcome
  -> Effect Unit
emitSharedOutputs profile options targetMains emitModular emitBundle outcomes = do
  let
    outDir = options.outputDir
    allHelpers = foldl (\acc o -> Set.union acc o.runtimeHelpers) Set.empty outcomes
  when emitModular do
    let w f c = mkdirAndWriteIfChanged outDir (joinPath outDir f) c
    w "package.json" "{\"type\":\"module\"}\n"
    unless options.devMode $ w ".purjs-dev-stamp" "release\n"
    if Set.isEmpty allHelpers then
      removeFileIfExists (joinPath outDir RN.runtimeModuleFile)
    else
      w RN.runtimeModuleFile (printRuntime allHelpers)
    for_ targetMains \mn ->
      mkdirAndWriteIfChanged (joinPath outDir mn) (joinPath (joinPath outDir mn) "main.mjs")
        (printEntrypoint mn)
  when emitBundle do
    let blocks = Array.mapMaybe _.bundleBlock outcomes
    Profile.measureEffect profile "bundle" "" $ for_ targetMains \mn ->
      mkdirAndWriteIfChanged (joinPath outDir mn) (joinPath (joinPath outDir mn) "main.bundle.mjs")
        (printBundleFromBlocks (ModuleName mn) blocks)
