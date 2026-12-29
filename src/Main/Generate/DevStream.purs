-- | Fused streaming JS emission callback for cold modular `--dev` builds:
-- | translates, prints, and writes each module inside `mu`'s DAG worker right
-- | after typechecking, dropping `CoreFn.Module` immediately to cut RSS.
module Main.Generate.DevStream
  ( DevOutcome
  , DevStreamHandle
  , DevStreamState
  , devStampValue
  , emitDevSharedOutputs
  , emitOneModule
  , emptyStreamState
  , initDevStream
  , writeCachedForeigns
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl, for_)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, isJust)
import Data.Set (Set)
import Data.Set as Set
import Effect (Effect)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Effect.Unsafe (unsafePerformEffect)
import Main.Options (EmissionMode(..), Options)
import Mu.Api as Mu
import Purjs.Build.FileEmission
  ( mkdirAndWriteIfChanged
  , removeFileIfExists
  , writeFileDirect
  , writeModuleFilesDirect
  )
import Purjs.Build.Parallel as Parallel
import Purjs.Build.Profile as Profile
import Purjs.CodeGen.DevDirect (codegenMuModuleWithContract)
import Purjs.Foreign.Contracts (matchesContract)
import Purjs.Foreign.JsFiles (ForeignScanCache, resolveForeignForStreamModule)
import Purjs.Frontend.MuHost as Host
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
import PureScript.Backend.Optimizer.CoreFn (ModuleName(..))

type DevOutcome =
  { runtimeHelpers :: Set String
  , bundleBlock :: Maybe BundleBlock
  }

devStampValue :: String
devStampValue = "dev-direct-v2\n"

type DevStreamState =
  { emitted :: Set String
  , mainExports :: Set String
  , runtimeHelpers :: Set String
  }

type DevStreamHandle =
  { onModuleCompiled :: Mu.CompiledModuleMem -> String
  , readState :: Effect (Either String DevStreamState)
  , drain :: Effect Unit
  }

emptyStreamState :: DevStreamState
emptyStreamState =
  { emitted: Set.empty
  , mainExports: Set.empty
  , runtimeHelpers: Set.empty
  }

-- | Initialize an async post-commit streaming emitter when building cold
-- | modular `--dev` outputs with `--main` (and without `--strict` or `--bundle`).
-- | Workers enqueue codegen+write onto a 4-thread pool and return immediately
-- | so `mu`'s DAG critical path is never stalled by codegen or APFS directory locks.
initDevStream
  :: Profile.Profile -> Options -> ForeignScanCache -> Effect (Maybe DevStreamHandle)
initDevStream profile options foreignCache = do
  let
    emitModular = options.emission /= EmitBundleOnly
    emitBundle = options.emission /= EmitModular
    eligibleBase = emitModular && not emitBundle && isJust options.mainModule && not
      options.strictWarnings
  if not eligibleBase then pure Nothing
  else do
    isCold <-
      if options.noCache || options.forceBuild then pure true
      else do
        stampRes <- Host.readTextFile (joinPath options.outputDir ".purjs-dev-stamp")
        pure (not (stampRes.ok && stampRes.value == devStampValue))
    if not isCold then pure Nothing
    else do
      void $ Host.mkdirAll options.outputDir
      queue <- Parallel.newAsyncQueue 4
      stateRef <- Ref.new emptyStreamState
      errRef <- Ref.new (Nothing :: Maybe String)
      pure $ Just
        { onModuleCompiled: \cm -> unsafePerformEffect do
            Parallel.enqueueAsync queue (streamOne profile options foreignCache stateRef errRef cm)
            pure ""
        , readState: do
            Parallel.awaitAsyncQueue queue
            Ref.read errRef >>= case _ of
              Just err -> pure (Left err)
              Nothing -> Right <$> Ref.read stateRef
        , drain: Parallel.awaitAsyncQueue queue
        }

streamOne
  :: Profile.Profile
  -> Options
  -> ForeignScanCache
  -> Ref DevStreamState
  -> Ref (Maybe String)
  -> Mu.CompiledModuleMem
  -> Effect Unit
streamOne profile options foreignCache stateRef errRef cm = do
  let modNameStr = cm.modKey
  eForeign <-
    if Array.null cm.coreModule.foreigns then pure (Just Nothing)
    else
      resolveForeignForStreamModule foreignCache options.ffiDirs modNameStr cm.modulePath >>=
        case _ of
          Just src -> pure (Just (Just src))
          Nothing -> pure Nothing
  case eForeign of
    Nothing ->
      Ref.modify_
        ( \prev -> case prev of
            Just _ -> prev
            Nothing -> Just ("Missing JS FFI file for module " <> modNameStr)
        )
        errRef
    Just mbForeign -> do
      let hasContract = hasDevForeignContract modNameStr mbForeign
      jsMod <- Profile.measurePure profile "translate" modNameStr \_ ->
        codegenMuModuleWithContract hasContract cm.coreModule
      rendered <- Profile.measurePure profile "print" modNameStr \_ ->
        if options.sourceMaps then
          let
            sourceFile = SourceMap.relativeSourcePath options.outputDir modNameStr
              cm.coreModule.modulePath
            bindingSpans = SourceMap.extractMuBindingSpans cm.coreModule
            res = printModuleWithSourceMap { sourceFile, bindingSpans } jsMod
          in
            { code: res.code, sourceMap: Just res.sourceMap }
        else { code: printModule jsMod, sourceMap: Nothing }
      let modDir = joinPath options.outputDir modNameStr
      Profile.measureEffect profile "js.write" modNameStr $
        writeModuleFilesDirect
          modDir
          rendered.code
          (isJust mbForeign)
          (fromMaybe "" mbForeign)
          (isJust rendered.sourceMap)
          (fromMaybe "" rendered.sourceMap)
      let hasMain = Array.elem "main" cm.coreModule.exports
      Ref.modify_
        ( \s ->
            { emitted: Set.insert modNameStr s.emitted
            , mainExports: if hasMain then Set.insert modNameStr s.mainExports else s.mainExports
            , runtimeHelpers:
                if Set.isEmpty jsMod.runtimeHelpers then s.runtimeHelpers
                else Set.union jsMod.runtimeHelpers s.runtimeHelpers
            }
        )
        stateRef

emitOneModule
  :: Profile.Profile
  -> Options
  -> Boolean
  -> Boolean
  -> Boolean
  -> Map ModuleName String
  -> Mu.CompiledModuleMem
  -> Effect DevOutcome
emitOneModule profile options emitModular emitBundle fullRebuild foreignMap cm = do
  let
    modNameStr = cm.modKey
    mbForeign = Map.lookup (ModuleName modNameStr) foreignMap
    writeOut = if fullRebuild then writeFileDirect else mkdirAndWriteIfChanged
  let hasContract = hasDevForeignContract modNameStr mbForeign
  jsMod <- Profile.measurePure profile "translate" modNameStr \_ ->
    codegenMuModuleWithContract hasContract cm.coreModule
  rendered <- Profile.measurePure profile "print" modNameStr \_ ->
    let
      modPair =
        if not emitModular then { code: Nothing, sourceMap: Nothing }
        else if options.sourceMaps then
          let
            sourceFile = SourceMap.relativeSourcePath options.outputDir modNameStr
              cm.coreModule.modulePath
            bindingSpans = SourceMap.extractMuBindingSpans cm.coreModule
            res = printModuleWithSourceMap { sourceFile, bindingSpans } jsMod
          in
            { code: Just res.code, sourceMap: Just res.sourceMap }
        else { code: Just (printModule jsMod), sourceMap: Nothing }
      bundleBlock =
        if emitBundle then
          Just (processBundleModule { jsModule: jsMod, foreignSource: mbForeign })
        else Nothing
    in
      { modularJs: modPair.code, sourceMap: modPair.sourceMap, bundleBlock }
  when emitModular do
    let modDir = joinPath options.outputDir modNameStr
    Profile.measureEffect profile "js.write" modNameStr do
      for_ mbForeign \fSrc ->
        writeOut modDir (joinPath modDir "foreign.js") fSrc
      for_ rendered.modularJs \code ->
        writeOut modDir (joinPath modDir "index.js") code
      for_ rendered.sourceMap \sm ->
        writeOut modDir (joinPath modDir "index.js.map") sm
  pure { runtimeHelpers: jsMod.runtimeHelpers, bundleBlock: rendered.bundleBlock }

hasDevForeignContract :: String -> Maybe String -> Boolean
hasDevForeignContract modNameStr = case _ of
  Just fSrc | modNameStr == "Foreign.Object" -> matchesContract (ModuleName modNameStr) fSrc
  _ -> false

writeCachedForeigns
  :: Options -> Map ModuleName String -> Array String -> Set String -> Effect Unit
writeCachedForeigns options foreignMap selectedKeys emittedSet =
  for_ selectedKeys \k ->
    when (not (Set.member k emittedSet)) $
      for_ (Map.lookup (ModuleName k) foreignMap) \fSrc -> do
        let modDir = joinPath options.outputDir k
        mkdirAndWriteIfChanged modDir (joinPath modDir "foreign.js") fSrc

emitDevSharedOutputs
  :: Profile.Profile
  -> Options
  -> Boolean
  -> Boolean
  -> Boolean
  -> Array String
  -> Set String
  -> Array DevOutcome
  -> Effect Unit
emitDevSharedOutputs
  profile
  options
  emitModular
  emitBundle
  fullRebuild
  targetMains
  streamedHelpers
  outcomes = do
  let
    outDir = options.outputDir
    writeOut = if fullRebuild then writeFileDirect else mkdirAndWriteIfChanged
    allHelpers = foldl (\acc o -> Set.union acc o.runtimeHelpers) streamedHelpers outcomes
  when emitModular do
    writeOut outDir (joinPath outDir "package.json") "{\"type\":\"module\"}\n"
    if fullRebuild then
      if Set.isEmpty allHelpers then
        removeFileIfExists (joinPath outDir RN.runtimeModuleFile)
      else
        writeOut outDir (joinPath outDir RN.runtimeModuleFile) (printRuntime allHelpers)
    else
      unless (Set.isEmpty allHelpers) do
        let runtimePath = joinPath outDir RN.runtimeModuleFile
        hasRt <- Host.fileExists runtimePath
        let
          helpersToWrite =
            if hasRt then Set.fromFoldable [ RN.failHelper, RN.bindingHelper ]
            else allHelpers
        mkdirAndWriteIfChanged outDir runtimePath (printRuntime helpersToWrite)
    writeOut outDir (joinPath outDir ".purjs-dev-stamp") devStampValue
    for_ targetMains \mn -> do
      let modDir = joinPath outDir mn
      writeOut modDir (joinPath modDir "main.mjs") (printEntrypoint mn)
  when emitBundle do
    let blocks = Array.mapMaybe _.bundleBlock outcomes
    Profile.measureEffect profile "bundle" "" do
      for_ targetMains \mn -> do
        let modDir = joinPath outDir mn
        writeOut modDir (joinPath modDir "main.bundle.mjs")
          (printBundleFromBlocks (ModuleName mn) blocks)
