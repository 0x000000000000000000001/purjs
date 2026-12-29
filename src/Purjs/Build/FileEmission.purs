-- | Preserve generated JS files whose UTF-8 bytes are already up to date, and
-- | prune stale purjs-emitted module directories when module sets shrink.
module Purjs.Build.FileEmission
  ( isMissingFile
  , mkdirAndWriteIfChanged
  , pruneStaleModuleDir
  , removeFileIfExists
  , syncEmittedModules
  , writeFileDirect
  , writeModuleFilesDirect
  , writeTextFileIfChanged
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (for_)
import Data.Maybe (isJust)
import Data.Set as Set
import Data.String as String
import Data.String.Pattern (Pattern(..))
import Effect (Effect)
import Effect.Aff (Aff, attempt, throwError)
import Effect.Class (liftEffect)
import Effect.Exception (Error)
import Node.Buffer as Buffer
import Node.Buffer.Immutable as ImmutableBuffer
import Node.Encoding (Encoding(..))
import Node.FS.Aff as FS
import Purjs.Frontend.MuHost.Fs (readTextFile)
import Purjs.Frontend.Path (joinPath)

foreign import isMissingFile :: Error -> Boolean
foreign import mkdirAndWriteIfChanged :: String -> String -> String -> Effect Unit
foreign import writeFileDirect :: String -> String -> String -> Effect Unit
foreign import writeModuleFilesDirect
  :: String -> String -> Boolean -> String -> Boolean -> String -> Effect Unit

foreign import removeFileIfExists :: String -> Effect Unit
foreign import pruneStaleModuleDir :: String -> Effect Unit

isSafeModuleName :: String -> Boolean
isSafeModuleName name =
  name /= ""
    && not (isJust (String.stripPrefix (Pattern ".") name))
    && not (String.contains (Pattern "/") name)
    && not (String.contains (Pattern "\\") name)

-- | Track emitted modules in `outputDir/.purjs-emitted-modules` and, when
-- | `pruneStale` is true, delete purjs-owned JS files (and empty module dirs)
-- | for modules that are no longer active without touching unrelated files.
syncEmittedModules :: String -> Boolean -> Array String -> Array String -> Effect Unit
syncEmittedModules outputDir pruneStale activeModules extraCandidates = do
  let
    activeSorted = Array.sort activeModules
    activeSet = Set.fromFoldable activeSorted
    manifestPath = joinPath outputDir ".purjs-emitted-modules"
  when pruneStale do
    prevRes <- readTextFile manifestPath
    let
      prevNames =
        if prevRes.ok then Array.filter (_ /= "") (String.split (Pattern "\n") prevRes.value)
        else []
      stale = Array.nub $
        Array.filter (\n -> isSafeModuleName n && not (Set.member n activeSet))
          (prevNames <> extraCandidates)
    for_ stale (\n -> pruneStaleModuleDir (joinPath outputDir n))
  mkdirAndWriteIfChanged outputDir manifestPath (String.joinWith "\n" activeSorted <> "\n")

writeTextFileIfChanged :: String -> String -> Aff Unit
writeTextFileIfChanged path contents = do
  let bytes = ImmutableBuffer.fromString contents UTF8
  previous <- attempt $ FS.readFile path
  unchanged <- case previous of
    Right buffer -> (_ == bytes) <$> liftEffect (Buffer.unsafeFreeze buffer)
    Left err | isMissingFile err -> pure false
    Left err -> throwError err
  unless unchanged do
    FS.writeTextFile UTF8 path contents
