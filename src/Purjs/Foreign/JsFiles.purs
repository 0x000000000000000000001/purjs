-- | Locate sibling JavaScript FFI modules (`<Module>.js`) beside `.purs` sources.
module Purjs.Foreign.JsFiles
  ( resolveForeignJs
  , foreignPathForSource
  , extractForeignModuleRefs
  , readForeignModuleRefsForSource
  , readForeignModuleRefsBatch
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
import Purjs.Frontend.MuHost as Host
import Purjs.Frontend.MuHost.Fs as HostFs
import Purjs.Frontend.Path (joinPath)
import PureScript.Backend.Optimizer.CoreFn (Module(..), ModuleName(..))

foreignPathForSource :: String -> Maybe String
foreignPathForSource srcPath =
  if SCU.takeRight 5 srcPath == ".purs" then
    Just (SCU.dropRight 5 srcPath <> ".js")
  else
    Nothing

-- | Resolve foreign `.js` sources in parallel for all modules declaring foreign
-- | imports. Checks explicit `--ffi` directories first (enabling clean FFI
-- | overrides), then falls back to the sibling `.js` beside `mod.path`.
resolveForeignJs
  :: forall ann
   . Array String
  -> Array (Module ann)
  -> Effect (Either (Array String) (Map ModuleName String))
resolveForeignJs extraFfiDirs modules = do
  let
    needed = Array.mapMaybe
      ( \(Module m) ->
          if Map.isEmpty m.foreign then Nothing
          else
            let
              ModuleName mnStr = m.name
              relModuleJs = String.joinWith "/" (String.split (Pattern ".") mnStr) <> ".js"
              candidates =
                map (\d -> joinPath d relModuleJs) extraFfiDirs
                  <> map (\d -> joinPath d (mnStr <> ".js")) extraFfiDirs
                  <> Array.catMaybes [ foreignPathForSource m.path ]
            in
              Just { name: m.name, mnStr, candidates }
      )
      modules
  if Array.null needed then pure (Right Map.empty)
  else do
    let allPaths = Array.nub (Array.concatMap _.candidates needed)
    readItems <- HostFs.readTextFilesPar allPaths
    let
      byPath = foldl
        (\acc it -> if it.ok then Map.insert it.path it.value acc else acc)
        Map.empty
        readItems
      folded = foldl (pickOne byPath) { errors: [], found: Map.empty } needed
    pure if Array.null folded.errors then Right folded.found else Left folded.errors
  where
  pickOne byPath acc item =
    case Array.findMap (\p -> Map.lookup p byPath) item.candidates of
      Just src -> acc { found = Map.insert item.name src acc.found }
      Nothing -> acc
        { errors = Array.snoc acc.errors ("Missing JS FFI file for module " <> item.mnStr) }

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
  let
    pairs = Array.mapMaybe (\p -> map (\jp -> Tuple p jp) (foreignPathForSource p)) srcPaths
  if Array.null pairs then pure Map.empty
  else do
    let jsPaths = map (\(Tuple _ jp) -> jp) pairs
    stats <- HostFs.statFilesPar jsPaths
    let
      existingJs = Array.mapMaybe (\s -> if s.exists then Just s.path else Nothing) stats
    if Array.null existingJs then pure Map.empty
    else do
      items <- HostFs.readTextFilesPar existingJs
      let
        refsByJs = foldl
          ( \acc it ->
              if it.ok then
                let
                  refs = extractForeignModuleRefs it.value
                in
                  if Array.null refs then acc else Map.insert it.path refs acc
              else acc
          )
          Map.empty
          items
      pure $ foldl
        ( \acc (Tuple srcPath jp) -> case Map.lookup jp refsByJs of
            Just refs -> Map.insert srcPath refs acc
            Nothing -> acc
        )
        Map.empty
        pairs
