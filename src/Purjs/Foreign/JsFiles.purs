-- | Locate sibling JavaScript FFI modules (`<Module>.js`) beside `.purs` sources.
module Purjs.Foreign.JsFiles
  ( resolveForeignJs
  , foreignPathForSource
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.String as String
import Data.String.CodeUnits as SCU
import Data.String.Pattern (Pattern(..))
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Purjs.Frontend.MuHost as Host
import Purjs.Frontend.Path (joinPath)
import PureScript.Backend.Optimizer.CoreFn (Module(..), ModuleName(..))

foreignPathForSource :: String -> Maybe String
foreignPathForSource srcPath =
  if SCU.takeRight 5 srcPath == ".purs" then
    Just (SCU.dropRight 5 srcPath <> ".js")
  else
    Nothing

-- | Resolve foreign `.js` sources for all modules declaring foreign imports.
-- | Checks explicit `--ffi` directories first (enabling clean FFI overrides),
-- | then falls back to the sibling `.js` beside `mod.path`.
resolveForeignJs
  :: forall ann
   . Array String
  -> Array (Module ann)
  -> Effect (Either (Array String) (Map ModuleName String))
resolveForeignJs extraFfiDirs modules = do
  results <- traverse lookupOne modules
  let
    go acc = case _ of
      Left err -> acc { errors = Array.snoc acc.errors err }
      Right Nothing -> acc
      Right (Just (Tuple mn src)) -> acc { found = Map.insert mn src acc.found }
    folded = Array.foldl go { errors: [], found: Map.empty } results
  pure if Array.null folded.errors then Right folded.found else Left folded.errors
  where
  lookupOne (Module m)
    | Map.isEmpty m.foreign = pure (Right Nothing)
    | otherwise = do
        let
          ModuleName mnStr = m.name
          relModuleJs = String.joinWith "/" (String.split (Pattern ".") mnStr) <> ".js"
          candidates =
            map (\d -> joinPath d relModuleJs) extraFfiDirs
              <> map (\d -> joinPath d (mnStr <> ".js")) extraFfiDirs
              <> Array.catMaybes [ foreignPathForSource m.path ]
        tryCandidates mnStr candidates

  tryCandidates mnStr candidates = case Array.uncons candidates of
    Nothing ->
      pure (Left ("Missing JS FFI file for module " <> mnStr))
    Just { head, tail } -> do
      res <- Host.readTextFile head
      if res.ok then
        pure (Right (Just (Tuple (ModuleName mnStr) res.value)))
      else
        tryCandidates mnStr tail
