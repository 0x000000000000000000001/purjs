-- | Explicit foreground `--watch` mode (zero background daemon).
module Main.Watch (runWatch) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Maybe (Maybe(..), isJust)
import Data.String as String
import Data.String.CodeUnits as SCU
import Data.String.Pattern (Pattern(..))
import Data.Traversable (traverse)
import Effect.Aff (Aff, attempt)
import Effect.Class (liftEffect)
import Effect.Console as Console
import Effect.Exception (message)
import Main.Options (Options)
import Purjs.Budget (watchPollIntervalMs)
import Purjs.Build.Watch (waitForSourceChange)
import Purjs.Frontend.MuHost as Host
import Purjs.Frontend.Path (dedupPreserve, joinPath, trimTrailingSlash)
import Purjs.Frontend.SpagoSources (discoverSpagoProject)

-- | Run an initial build, then watch PureScript sources, JS FFI files, and
-- | manifests until `SIGINT`/`SIGTERM` stops the process cleanly.
runWatch :: Options -> Aff Unit -> Aff Unit
runWatch options runBuild = do
  runOnce
  loop
  where
  logMsg msg = when (not options.quiet) $ liftEffect (Console.error msg)

  runOnce = do
    outcome <- attempt runBuild
    case outcome of
      Right _ -> pure unit
      Left err -> liftEffect $ Console.error ("[purjs] --watch build error: " <> message err)

  loop = do
    files <- discoverWatchedFiles options
    let
      dirs = watchedSourceDirs options.outputDir files
      targets = dedupPreserve (files <> dirs)
    logMsg
      ( "[purjs] --watch: watching " <> show (Array.length files) <>
          " file(s) (Ctrl+C to stop)"
      )
    changed <- waitForSourceChange targets watchPollIntervalMs
    if not changed then
      logMsg "[purjs] --watch: stopped cleanly"
    else do
      logMsg "[purjs] --watch: change detected, rebuilding..."
      runOnce
      loop

discoverWatchedFiles :: Options -> Aff (Array String)
discoverWatchedFiles options = do
  let useSpago = options.spagoMode || Array.null options.sources
  { spagoPurs, spagoJsGlobs } <- discoverSpagoWatched useSpago options
  manifests <- discoverManifests useSpago
  explicitPurs <-
    if Array.null options.sources then pure []
    else liftEffect (Host.expandGlobs options.sources)
  explicitJs <- discoverCompanionJs explicitPurs
  let
    ffiGlobs = map (\dir -> joinPath dir "**/*.js") (Array.filter (_ /= "") options.ffiDirs)
    allJsGlobs = dedupPreserve (spagoJsGlobs <> ffiGlobs)
  discoveredJs <-
    if Array.null allJsGlobs then pure []
    else liftEffect (Host.expandGlobs allJsGlobs)
  let
    allFiles = dedupPreserve
      (spagoPurs <> explicitPurs <> discoveredJs <> explicitJs <> manifests)
  if Array.null allFiles then
    liftEffect
      (Host.expandGlobs [ "src/**/*.purs", "test/**/*.purs", "src/**/*.js", "test/**/*.js" ])
  else
    pure allFiles

discoverSpagoWatched
  :: Boolean -> Options -> Aff { spagoPurs :: Array String, spagoJsGlobs :: Array String }
discoverSpagoWatched false _ = pure { spagoPurs: [], spagoJsGlobs: [] }
discoverSpagoWatched true options = do
  res <- liftEffect
    ( discoverSpagoProject
        { includeTests: options.spagoTest
        , packageName: options.spagoPackage
        , workspaceDir: "."
        }
    )
  pure case res of
    Right proj ->
      let
        localDirs = Array.filter (not <<< isSpagoCacheDir) proj.packageDirs
        jsGlobs = Array.concatMap
          ( \dir ->
              [ joinPath dir "src/**/*.js" ]
                <> (if options.spagoTest then [ joinPath dir "test/**/*.js" ] else [])
          )
          localDirs
      in
        { spagoPurs: proj.files, spagoJsGlobs: jsGlobs }
    Left _ ->
      { spagoPurs: []
      , spagoJsGlobs:
          [ "src/**/*.js" ] <> (if options.spagoTest then [ "test/**/*.js" ] else [])
      }

discoverManifests :: Boolean -> Aff (Array String)
discoverManifests false = pure []
discoverManifests true = liftEffect do
  candidates <- traverse
    (\p -> map (\ex -> if ex then Just p else Nothing) (Host.fileExists p))
    [ "spago.yaml", "spago.lock", "package.json" ]
  pure (Array.catMaybes candidates)

discoverCompanionJs :: Array String -> Aff (Array String)
discoverCompanionJs pursFiles =
  if Array.null pursFiles then pure []
  else liftEffect do
    let candidates = Array.mapMaybe pursToJsPath pursFiles
    checked <- traverse
      (\p -> map (\ex -> if ex then Just p else Nothing) (Host.fileExists p))
      candidates
    pure (Array.catMaybes checked)

watchedSourceDirs :: String -> Array String -> Array String
watchedSourceDirs outputDir files =
  let
    cleanOut = trimTrailingSlash outputDir
    isWatchedDir d =
      d /= "" && d /= "." && d /= "/" && d /= cleanOut
        && not (isSpagoCacheDir d)
        && not (isJust (String.stripPrefix (Pattern (cleanOut <> "/")) d))
  in
    dedupPreserve $ Array.filter isWatchedDir $ Array.mapMaybe parentDir files

parentDir :: String -> Maybe String
parentDir p = case String.lastIndexOf (Pattern "/") p of
  Nothing -> Nothing
  Just idx -> Just (SCU.take idx p)

isSpagoCacheDir :: String -> Boolean
isSpagoCacheDir dir =
  dir == ".spago"
    || String.contains (Pattern ".spago/") dir
    || String.contains (Pattern "/.spago") dir

pursToJsPath :: String -> Maybe String
pursToJsPath p =
  if SCU.takeRight 5 p == ".purs" then Just (SCU.dropRight 5 p <> ".js")
  else Nothing
