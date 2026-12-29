-- | Load pre-generated TAST `corefn.json` files for `--from-corefn` mode.
module Purjs.Build.CoreFnInputs
  ( LoadedInputs
  , loadCoreFnInputs
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (all)
import Data.List (List)
import Data.List as List
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Newtype (unwrap)
import Data.Tuple (Tuple(..))
import Effect.Aff (Aff, attempt, throwError)
import Effect.Class (liftEffect)
import Effect.Console as Console
import Effect.Exception (error)
import Node.Buffer as Buffer
import Node.Buffer.Immutable as Bytes
import Node.Encoding (Encoding(..))
import Node.FS.Aff as FS
import Node.FS.Stats as Stats
import Purjs.Build.CacheBin (sha256Utf8)
import Purjs.Build.FileEmission (isMissingFile)
import Purjs.Build.Profile as Profile
import PureScript.Backend.Optimizer.CoreFn (Ann, Module(..))
import PureScript.Backend.Optimizer.CoreFn.Json.Text (parseModule)
import PureScript.Backend.Optimizer.CoreFn.Sort (sortModules)
import Purlog.Demand (ModuleFacts)

type LoadedInputs =
  { modules :: List (Module Ann)
  , digests :: Map String String
  , demandFacts :: Map String ModuleFacts
  , cacheable :: Boolean
  , prepareFresh :: Module Ann -> Aff (Module Ann)
  , materializeAll :: List (Module Ann) -> Aff (List (Module Ann))
  }

type CapturedModule = { mod :: Module Ann, digest :: String }
type ReadResult = { captured :: Maybe CapturedModule, valid :: Boolean }

absentRead :: ReadResult
absentRead = { captured: Nothing, valid: true }

readModule :: Profile.Profile -> String -> Aff ReadResult
readModule profile file = do
  statResult <- Profile.measureAff profile "corefn.read" "" \_ -> attempt (FS.stat file)
  case statResult of
    Right stat | Stats.isFile stat -> do
      buffer <- Profile.measureAff profile "corefn.read" "" \_ -> FS.readFile file
      bytes <- liftEffect (Buffer.unsafeFreeze buffer)
      let text = Bytes.toString UTF8 bytes
      decoded <- liftEffect $ Profile.measurePure profile "corefn.decode" "" \_ -> do
        mod <- parseModule text
        pure { mod, digest: sha256Utf8 text }
      case decoded of
        Left err -> do
          liftEffect $ Console.error ("[purjs] Failed to decode " <> file <> ": " <> err)
          pure { captured: Nothing, valid: false }
        Right captured -> pure { captured: Just captured, valid: true }
    Right _ -> pure absentRead
    Left err | isMissingFile err -> pure absentRead
    Left err -> do
      liftEffect $ Console.error ("[purjs] Failed to stat " <> file <> ": " <> show err)
      pure { captured: Nothing, valid: false }

readDirectory :: Profile.Profile -> String -> String -> Aff ReadResult
readDirectory profile outputDir dir = do
  let dirPath = outputDir <> "/" <> dir
  statResult <- Profile.measureAff profile "corefn.read" "" \_ -> attempt (FS.stat dirPath)
  case statResult of
    Right stat | Stats.isDirectory stat -> readModule profile (dirPath <> "/corefn.json")
    Right _ -> pure absentRead
    Left err | isMissingFile err -> pure absentRead
    Left err -> do
      liftEffect $ Console.error ("[purjs] Failed to stat " <> dirPath <> ": " <> show err)
      pure { captured: Nothing, valid: false }

loadCoreFnInputs :: Profile.Profile -> Int -> String -> Aff LoadedInputs
loadCoreFnInputs profile _jobs outputDir = do
  dirRes <- attempt $ Profile.measureAff profile "corefn.read" "" \_ -> FS.readdir outputDir
  files <- case dirRes of
    Left err ->
      throwError
        (error ("Failed to read --from-corefn directory " <> outputDir <> ": " <> show err))
    Right xs -> pure xs
  results <- loadSeq files []
  let
    captured = Array.mapMaybe _.captured results
    digests = Map.fromFoldable $
      map (\{ mod: Module m, digest } -> Tuple (unwrap m.name) digest) captured
  when (Array.null captured) $
    throwError (error ("No corefn.json modules found under " <> outputDir))
  modules <- liftEffect $ Profile.measurePure profile "corefn.sort" "" \_ ->
    sortModules (List.fromFoldable (map _.mod captured))
  pure
    { modules
    , digests
    , demandFacts: Map.empty
    , cacheable: all _.valid results && Map.size digests == Array.length captured
    , prepareFresh: pure
    , materializeAll: pure
    }
  where
  loadSeq remaining acc = case Array.uncons remaining of
    Nothing -> pure acc
    Just { head, tail } -> do
      r <- readDirectory profile outputDir head
      loadSeq tail (Array.snoc acc r)
