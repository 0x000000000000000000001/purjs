-- | Locate sibling JavaScript FFI modules (`<Module>.js`) beside `.purs` sources.
module Purjs.Foreign.JsFiles
  ( ForeignScanCache
  , ForeignSpec
  , newForeignScanCache
  , preloadForeignPathsCached
  , resolveForeignJs
  , resolveForeignJsBySpecs
  , resolveForeignJsBySpecsCached
  , resolveForeignForStreamModule
  , foreignPathForSource
  , extractForeignModuleRefs
  , readForeignModuleRefsForSource
  , readForeignModuleRefsBatch
  , readForeignModuleRefsBatchCached
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.String as String
import Data.String.CodeUnits as SCU
import Data.String.Pattern (Pattern(..))
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Purjs.Frontend.MuHost as Host
import Purjs.Frontend.MuHost.Fs as HostFs
import Purjs.Frontend.Path (joinPath)
import PureScript.Backend.Optimizer.CoreFn (Module(..), ModuleName(..))

type ForeignScanCache = Ref (Map String (Maybe String))

newForeignScanCache :: Effect ForeignScanCache
newForeignScanCache = Ref.new Map.empty

-- | Batch stat + read any `.js` paths not yet present in `cache` and return
-- | the updated immutable snapshot map (`Nothing` caches confirmed absence).
preloadForeignPathsCached
  :: ForeignScanCache -> Array String -> Effect (Map String (Maybe String))
preloadForeignPathsCached cache paths = do
  cur <- Ref.read cache
  let missing = Array.nub (Array.filter (\p -> not (Map.member p cur)) paths)
  if Array.null missing then pure cur
  else do
    stats <- HostFs.statFilesPar missing
    let existing = Array.mapMaybe (\s -> if s.exists then Just s.path else Nothing) stats
    readItems <-
      if Array.null existing then pure []
      else HostFs.readTextFilesPar existing
    let
      withAbsent = foldl (\acc p -> Map.insert p Nothing acc) cur missing
      updated = foldl
        (\acc it -> if it.ok then Map.insert it.path (Just it.value) acc else acc)
        withAbsent
        readItems
    Ref.write updated cache
    pure updated

foreignPathForSource :: String -> Maybe String
foreignPathForSource srcPath =
  if SCU.takeRight 5 srcPath == ".purs" then
    Just (SCU.dropRight 5 srcPath <> ".js")
  else
    Nothing

type ForeignSpec =
  { name :: ModuleName
  , path :: String
  , required :: Boolean
  }

-- | Resolve foreign `.js` sources in parallel for all modules declaring foreign
-- | imports. Checks explicit `--ffi` directories first (enabling clean FFI
-- | overrides), then falls back to the sibling `.js` beside `mod.path`.
resolveForeignJs
  :: forall ann
   . Array String
  -> Array (Module ann)
  -> Effect (Either (Array String) (Map ModuleName String))
resolveForeignJs extraFfiDirs modules =
  resolveForeignJsBySpecs extraFfiDirs $
    Array.mapMaybe
      ( \(Module m) ->
          if Map.isEmpty m.foreign then Nothing
          else Just { name: m.name, path: m.path, required: true }
      )
      modules

-- | Resolve foreign `.js` files in parallel from lightweight module specs
-- | (`required: true` reports missing files; `required: false` returns any
-- | existing override or sibling `.js` without failing when absent).
resolveForeignJsBySpecs
  :: Array String
  -> Array ForeignSpec
  -> Effect (Either (Array String) (Map ModuleName String))
resolveForeignJsBySpecs extraFfiDirs specs = do
  cache <- newForeignScanCache
  resolveForeignJsBySpecsCached cache extraFfiDirs specs

-- | Same as `resolveForeignJsBySpecs`, reusing an in-memory `ForeignScanCache`.
resolveForeignJsBySpecsCached
  :: ForeignScanCache
  -> Array String
  -> Array ForeignSpec
  -> Effect (Either (Array String) (Map ModuleName String))
resolveForeignJsBySpecsCached cache extraFfiDirs specs = do
  if Array.null specs then pure (Right Map.empty)
  else do
    let
      items = map (mkForeignItem extraFfiDirs) specs
      allPaths = Array.nub (Array.concatMap _.candidates items)
    byPath <- preloadForeignPathsCached cache allPaths
    let folded = foldl (pickOne byPath) { errors: [], found: Map.empty } items
    pure if Array.null folded.errors then Right folded.found else Left folded.errors
  where
  pickOne byPath acc item =
    case Array.findMap (\p -> join (Map.lookup p byPath)) item.candidates of
      Just src -> acc { found = Map.insert item.name src acc.found }
      Nothing ->
        if item.required then
          acc { errors = Array.snoc acc.errors ("Missing JS FFI file for module " <> item.mnStr) }
        else acc

mkForeignItem
  :: Array String
  -> ForeignSpec
  -> { name :: ModuleName, mnStr :: String, required :: Boolean, candidates :: Array String }
mkForeignItem extraFfiDirs spec =
  let
    ModuleName mnStr = spec.name
    candidates = foreignCandidatePaths extraFfiDirs mnStr spec.path
  in
    { name: spec.name, mnStr, required: spec.required, candidates }

foreignCandidatePaths :: Array String -> String -> String -> Array String
foreignCandidatePaths extraFfiDirs mnStr srcPath =
  let
    relModuleJs = String.joinWith "/" (String.split (Pattern ".") mnStr) <> ".js"
  in
    map (\d -> joinPath d relModuleJs) extraFfiDirs
      <> map (\d -> joinPath d (mnStr <> ".js")) extraFfiDirs
      <> Array.catMaybes [ foreignPathForSource srcPath ]

-- | Resolve a single module's foreign `.js` during parallel streaming emit,
-- | checking `cache` first to avoid redundant syscalls when preloaded.
resolveForeignForStreamModule
  :: ForeignScanCache -> Array String -> String -> String -> Effect (Maybe String)
resolveForeignForStreamModule cache extraFfiDirs mnStr srcPath = do
  snap <- Ref.read cache
  go snap (foreignCandidatePaths extraFfiDirs mnStr srcPath) 0
  where
  go snap cands i = case Array.index cands i of
    Nothing -> pure Nothing
    Just p -> case Map.lookup p snap of
      Just (Just src) -> pure (Just src)
      Just Nothing -> go snap cands (i + 1)
      Nothing -> do
        res <- Host.readTextFile p
        if res.ok then do
          Ref.modify_ (Map.insert p (Just res.value)) cache
          pure (Just res.value)
        else do
          Ref.modify_ (Map.insert p Nothing) cache
          go snap cands (i + 1)

-- | Scan a JavaScript FFI file for relative PureScript module references of the
-- | form `"../<ModuleName>/index.js"` or `'../<ModuleName>/index.js'`.
extractForeignModuleRefs :: String -> Array String
extractForeignModuleRefs src =
  if not (String.contains (Pattern "/index.js") src) then []
  else Array.nub (scanQuote "\"" src <> scanQuote "'" src)
  where
  scanQuote q text =
    let
      prefix = q <> "../"
      suffix = "/index.js" <> q
      parts = String.split (Pattern prefix) text
    in
      Array.mapMaybe
        ( \part -> case String.indexOf (Pattern suffix) part of
            Just idx | idx > 0 ->
              let
                mn = SCU.take idx part
              in
                if String.contains (Pattern "/") mn || String.contains (Pattern "\n") mn then
                  Nothing
                else Just mn
            _ -> Nothing
        )
        (Array.drop 1 parts)

-- | Read sibling `.js` file for a `.purs` path (if present) and extract any
-- | `../<ModuleName>/index.js` references.
readForeignModuleRefsForSource :: String -> Effect (Array String)
readForeignModuleRefsForSource srcPath = case foreignPathForSource srcPath of
  Nothing -> pure []
  Just jsPath -> do
    res <- Host.readTextFile jsPath
    pure if res.ok then extractForeignModuleRefs res.value else []

-- | Batch parallel read of sibling `.js` files for `.purs` paths, returning only
-- | those `.purs` paths whose sibling `.js` references `../<Mod>/index.js`.
readForeignModuleRefsBatch :: Array String -> Effect (Map String (Array String))
readForeignModuleRefsBatch srcPaths = do
  cache <- newForeignScanCache
  readForeignModuleRefsBatchCached cache srcPaths

-- | Same as `readForeignModuleRefsBatch`, backed by a shared `ForeignScanCache`.
readForeignModuleRefsBatchCached
  :: ForeignScanCache -> Array String -> Effect (Map String (Array String))
readForeignModuleRefsBatchCached cache srcPaths = do
  let
    pairs = Array.mapMaybe (\p -> map (\jp -> Tuple p jp) (foreignPathForSource p)) srcPaths
  if Array.null pairs then pure Map.empty
  else do
    let jsPaths = map (\(Tuple _ jp) -> jp) pairs
    byPath <- preloadForeignPathsCached cache jsPaths
    pure $ foldl
      ( \acc (Tuple srcPath jp) -> case join (Map.lookup jp byPath) of
          Just src ->
            let
              refs = extractForeignModuleRefs src
            in
              if Array.null refs then acc else Map.insert srcPath refs acc
          Nothing -> acc
      )
      Map.empty
      pairs
