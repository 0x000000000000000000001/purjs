-- | CLI option parsing, usage help, and version identity for purjs.
module Main.Options
  ( EmissionMode(..)
  , Options
  , expandArgs
  , parseOptions
  , purjsVersion
  , usageText
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Int as Int
import Data.Maybe (Maybe(..), isJust)
import Data.String as String
import Data.String.CodeUnits as SCU
import Data.String.Pattern (Pattern(..))
import Purjs.Budget as Budget

purjsVersion :: String
purjsVersion = "1.0.2"

data EmissionMode
  = EmitModular
  | EmitModularAndBundle
  | EmitBundleOnly

derive instance Eq EmissionMode

type Options =
  { mainModule :: Maybe String
  , extraRoots :: Array String
  , outputDir :: String
  , explicitOutputDir :: Boolean
  , ffiDirs :: Array String
  , devMode :: Boolean
  , releaseFlag :: Boolean
  , emission :: EmissionMode
  , sourceMaps :: Boolean
  , watch :: Boolean
  , jobs :: Maybe Int
  , profileBuild :: Boolean
  , spagoMode :: Boolean
  , spagoTest :: Boolean
  , spagoPackage :: Maybe String
  , sources :: Array String
  , fromCoreFn :: Boolean
  , emitTcorefn :: Boolean
  , forceBuild :: Boolean
  , strictWarnings :: Boolean
  , censorCodes :: Array String
  , jsonErrors :: Boolean
  , rewriteLimit :: Int
  , noCache :: Boolean
  , daemon :: Boolean
  , noDaemon :: Boolean
  , daemonSocket :: Maybe String
  , verbose :: Boolean
  , quiet :: Boolean
  }

defaultOptions :: Options
defaultOptions =
  { mainModule: Nothing
  , extraRoots: []
  , outputDir: "output"
  , explicitOutputDir: false
  , ffiDirs: []
  , devMode: false
  , releaseFlag: false
  , emission: EmitModular
  , sourceMaps: false
  , watch: false
  , jobs: Nothing
  , profileBuild: false
  , spagoMode: false
  , spagoTest: false
  , spagoPackage: Nothing
  , sources: []
  , fromCoreFn: false
  , emitTcorefn: false
  , forceBuild: false
  , strictWarnings: false
  , censorCodes: []
  , jsonErrors: false
  , rewriteLimit: Budget.defaultRewriteLimit
  , noCache: false
  , daemon: false
  , noDaemon: false
  , daemonSocket: Nothing
  , verbose: false
  , quiet: false
  }

-- | Split `--flag=value` into `[ "--flag", "value" ]` while preserving spaces inside values.
expandArgs :: Array String -> Array String
expandArgs = Array.concatMap expandOne
  where
  expandOne arg
    | SCU.take 2 arg == "--" =
        case String.indexOf (Pattern "=") arg of
          Just idx -> [ SCU.take idx arg, SCU.drop (idx + 1) arg ]
          Nothing -> [ arg ]
    | otherwise = [ arg ]

parseOptions :: Array String -> Either String Options
parseOptions args = do
  parsed <- go 0 defaultOptions
  when (parsed.devMode && parsed.releaseFlag) $
    Left "--dev and --release are mutually exclusive"
  when (parsed.daemon && parsed.noDaemon) $
    Left "--daemon and --no-daemon are mutually exclusive"
  when (parsed.daemon && parsed.watch) $
    Left "--daemon and --watch are mutually exclusive"
  when (parsed.verbose && parsed.quiet) $
    Left "--verbose and --quiet are mutually exclusive"
  when (parsed.rewriteLimit <= 0) $
    Left "--rewrite-limit must be a positive integer"
  case parsed.jobs of
    Just j | j <= 0 || j > 64 -> Left "--jobs must be an integer between 1 and 64"
    _ -> pure unit
  pure parsed
  where
  len = Array.length args

  go :: Int -> Options -> Either String Options
  go i acc
    | i >= len = Right acc
    | otherwise = case Array.index args i of
        Nothing -> Right acc
        Just flag -> case flag of
          "--main" -> needVal flag (i + 1) \v ->
            go (i + 2) (acc { mainModule = Just v })
          "--roots" -> needVal flag (i + 1) \v ->
            let
              roots = Array.filter (_ /= "") (map String.trim (String.split (Pattern ",") v))
            in
              go (i + 2) (acc { extraRoots = acc.extraRoots <> roots })
          "--output" -> needVal flag (i + 1) \v ->
            go (i + 2) (acc { outputDir = v, explicitOutputDir = true })
          "--ffi" -> needVal flag (i + 1) \v ->
            go (i + 2) (acc { ffiDirs = Array.snoc acc.ffiDirs v })
          "--dev" ->
            go (i + 1) (acc { devMode = true })
          "--release" ->
            go (i + 1) (acc { releaseFlag = true })
          "--bundle" ->
            go (i + 1) (acc { emission = EmitModularAndBundle })
          "--bundle-only" ->
            go (i + 1) (acc { emission = EmitBundleOnly })
          "--source-maps" ->
            go (i + 1) (acc { sourceMaps = true })
          "--watch" ->
            go (i + 1) (acc { watch = true })
          "--jobs" -> needVal flag (i + 1) \v ->
            case Int.fromString v of
              Just n -> go (i + 2) (acc { jobs = Just n })
              Nothing -> Left ("Invalid integer for --jobs: " <> v)
          "--profile-build" ->
            go (i + 1) (acc { profileBuild = true })
          "--spago" ->
            go (i + 1) (acc { spagoMode = true })
          "--spago-test" ->
            go (i + 1) (acc { spagoMode = true, spagoTest = true })
          "--spago-package" -> needVal flag (i + 1) \v ->
            go (i + 2) (acc { spagoMode = true, spagoPackage = Just v })
          "--sources" -> needVal flag (i + 1) \v ->
            go (i + 2) (acc { sources = Array.snoc acc.sources v })
          "--from-corefn" ->
            go (i + 1) (acc { fromCoreFn = true })
          "--emit-tcorefn" ->
            go (i + 1) (acc { emitTcorefn = true })
          "--force" ->
            go (i + 1) (acc { forceBuild = true })
          "--strict" ->
            go (i + 1) (acc { strictWarnings = true })
          "--censor-codes" -> needVal flag (i + 1) \v ->
            let
              codes = Array.filter (_ /= "") (map String.trim (String.split (Pattern ",") v))
            in
              go (i + 2) (acc { censorCodes = acc.censorCodes <> codes })
          "--json-errors" ->
            go (i + 1) (acc { jsonErrors = true })
          "--rewrite-limit" -> needVal flag (i + 1) \v ->
            case Int.fromString v of
              Just n -> go (i + 2) (acc { rewriteLimit = n })
              Nothing -> Left ("Invalid integer for --rewrite-limit: " <> v)
          "--no-cache" ->
            go (i + 1) (acc { noCache = true })
          "--daemon" ->
            go (i + 1) (acc { daemon = true })
          "--no-daemon" ->
            go (i + 1) (acc { noDaemon = true })
          "--socket" -> needVal flag (i + 1) \v ->
            go (i + 2) (acc { daemonSocket = Just v })
          "--verbose" ->
            go (i + 1) (acc { verbose = true })
          "-q" ->
            go (i + 1) (acc { quiet = true })
          "--quiet" ->
            go (i + 1) (acc { quiet = true })
          _
            | SCU.take 1 flag == "-" ->
                Left ("Unknown option: " <> flag)
            | otherwise ->
                go (i + 1) (acc { sources = Array.snoc acc.sources flag })

  needVal :: String -> Int -> (String -> Either String Options) -> Either String Options
  needVal flag nextIdx k = case Array.index args nextIdx of
    Nothing -> Left ("Missing value for " <> flag)
    Just v | isJust (String.stripPrefix (Pattern "--") v) ->
      Left ("Missing value for " <> flag)
    Just v -> k v

usageText :: String
usageText = String.joinWith "\n"
  [ "purjs " <> purjsVersion <> " - Autonomous super-optimized PureScript-to-JavaScript compiler"
  , ""
  , "Usage:"
  , "  purjs [options]                       Compile PureScript to optimized ES2022+ JavaScript"
  , "  purjs init [dir] [--force]            Scaffold a zero-dependency starter project"
  , "  purjs daemon <start|stop|status>      Manage persistent resident build daemon"
  , "  purjs --version                       Print version and exit"
  , "  purjs --help                          Print this help message"
  , ""
  , "Options:"
  , "  --main <Module>         Entry module (enables reachability pruning and entrypoint emission)"
  , "  --roots <csv>           Additional root modules for multi-entry reachability and demand pruning"
  , "  --output <dir>          Output directory (default: output)"
  , "  --bundle                Emit both modular ESM files and single-file main.bundle.mjs"
  , "  --bundle-only           Emit only single-file output/<Main>/main.bundle.mjs"
  , "  --source-maps           Emit Source Map v3 files (index.js.map) for modular outputs"
  , "  --dev                   Fast development profile (skips heavy cross-module passes)"
  , "  --release               Optimized release profile (default)"
  , "  --watch                 Watch .purs and .js files and rebuild on changes (foreground)"
  , "  --jobs <int>            Number of parallel compiler worker threads (default: P-cores)"
  , "  --profile-build         Emit JSON per-phase build profile timings on stderr"
  , "  --ffi <dir>             Additional directory searched for <Module>.js FFI files"
  , "  --spago                 Discover sources from spago.yaml / spago.lock via embedded mu"
  , "  --spago-test            Include test/**/*.purs and test dependencies"
  , "  --spago-package <name>  Select a single package in a multi-package Spago workspace"
  , "  --sources <glob>        Compile explicit .purs file(s) or globs (repeatable)"
  , "  --from-corefn           Read pre-generated TAST corefn.json files instead of running mu"
  , "  --emit-tcorefn          Also emit output/<Module>/corefn.json alongside in-memory IR"
  , "  --force                 Bypass .mu-cache and recompile all modules from scratch"
  , "  --strict                Fail on uncensored warnings"
  , "  --censor-codes <csv>    Silence comma-separated warning codes"
  , "  --json-errors           Emit PureScript-compatible JSON diagnostics"
  , "  --rewrite-limit <int>   PBO rewrite limit per binding (default: 10000)"
  , "  --no-cache              Disable incremental caches"
  , "  --daemon                Execute build via persistent resident daemon (or set PURJS_DAEMON=1)"
  , "  --no-daemon             Disable persistent daemon even when PURJS_DAEMON=1 is set"
  , "  --socket <path>         Override Unix socket path for --daemon / purjs daemon"
  , "  --verbose               Print detailed phase timings and module diagnostics"
  , "  -q, --quiet             Suppress progress timings on stderr"
  , "  -v, -V, --version       Print version"
  , "  -h, --help              Print help"
  ]
