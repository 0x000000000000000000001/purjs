-- | Scaffold a runnable zero-dependency PureScript-to-JavaScript starter project.
module Main.Init (runInit) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (for_)
import Data.Maybe (Maybe(..))
import Data.String as String
import Data.String.CodeUnits as SCU
import Effect (Effect)
import Effect.Console as Console
import Purjs.Frontend.MuHost as Host
import Purjs.Frontend.Path (joinPath)

type InitOpts =
  { targetDir :: String
  , force :: Boolean
  }

parseInitArgs :: Array String -> Either String InitOpts
parseInitArgs args = go 0 { targetDir: ".", force: false }
  where
  go i acc = case Array.index args i of
    Nothing -> Right acc
    Just "--force" -> go (i + 1) (acc { force = true })
    Just flag | SCU.take 1 flag == "-" -> Left ("Unknown option for init: " <> flag)
    Just dir -> go (i + 1) (acc { targetDir = dir })

runInit :: Effect Unit -> Array String -> Effect Unit
runInit exitFailure args = case parseInitArgs args of
  Left err -> do
    Console.error ("[purjs] error: " <> err)
    exitFailure
  Right opts -> do
    let
      dir = opts.targetDir
      files =
        [ { rel: "package.json", body: starterPackageJson }
        , { rel: "spago.yaml", body: starterSpagoYaml }
        , { rel: "src/Main.purs", body: starterMainPurs }
        , { rel: "src/Main.js", body: starterMainJs }
        , { rel: ".gitignore", body: starterGitignore }
        ]
    conflicts <-
      if opts.force then pure []
      else
        Array.catMaybes <$> Array.foldM
          ( \acc f -> do
              ex <- Host.fileExists (joinPath dir f.rel)
              pure (Array.snoc acc (if ex then Just f.rel else Nothing))
          )
          []
          files
    if not (Array.null conflicts) then do
      Console.error
        ( "[purjs] error: refusing to overwrite existing file(s): "
            <> String.joinWith ", " conflicts
            <> " (pass --force to overwrite)"
        )
      exitFailure
    else do
      void $ Host.mkdirAll (joinPath dir "src")
      for_ files \f -> do
        let path = joinPath dir f.rel
        res <- Host.writeTextFile path f.body
        when (not res.ok) do
          Console.error ("[purjs] error: failed to write " <> path <> ": " <> res.error)
          exitFailure
      Console.log ("Initialized purjs project in " <> dir)
      Console.log "Next steps:"
      when (dir /= ".") $ Console.log ("  cd " <> dir)
      Console.log "  purjs --main Main && node output/Main/main.mjs"
      Console.log "  purjs --daemon --dev --main Main   (fast inner loop)"

starterPackageJson :: String
starterPackageJson = String.joinWith "\n"
  [ "{"
  , "  \"name\": \"hello\","
  , "  \"private\": true,"
  , "  \"type\": \"module\","
  , "  \"scripts\": {"
  , "    \"dev\": \"purjs --daemon --dev --main Main\","
  , "    \"build\": \"purjs --main Main\","
  , "    \"start\": \"node output/Main/main.mjs\""
  , "  }"
  , "}"
  , ""
  ]

starterSpagoYaml :: String
starterSpagoYaml = String.joinWith "\n"
  [ "package:"
  , "  name: hello"
  , "  dependencies: []"
  , ""
  ]

starterMainPurs :: String
starterMainPurs = String.joinWith "\n"
  [ "module Main where"
  , ""
  , "foreign import data Effect :: Type -> Type"
  , "foreign import log :: String -> Effect Unit"
  , "foreign import greet :: String -> String"
  , ""
  , "main :: Effect Unit"
  , "main = log (greet \"purjs\")"
  , ""
  ]

starterMainJs :: String
starterMainJs = String.joinWith "\n"
  [ "export const log = (msg) => () => {"
  , "  console.log(msg);"
  , "};"
  , ""
  , "export const greet = (name) => `Hello from ${name}!`;"
  , ""
  ]

starterGitignore :: String
starterGitignore = String.joinWith "\n"
  [ "output/"
  , ".spago/"
  , ".purmeta/"
  , ".mu-cache/"
  , ""
  ]
