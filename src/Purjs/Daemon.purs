-- | Persistent Unix-socket build daemon (`purjs daemon` / `purjs --daemon`).
-- | Keeps warm in-memory workspace file snapshots, PackCache, and worker pools
-- | across invocations for sub-5ms no-op checks and fast incremental rebuilds
-- | with 100% byte-identical outputs to cold CLI builds.
module Purjs.Daemon
  ( isDaemonSupported
  , daemonEnvEnabled
  , isInteractiveStderr
  , defaultSocketPath
  , runDaemonCommand
  , runViaDaemonClient
  , runAffSync
  , exitWithCode
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl)
import Data.Int as Int
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.String as String
import Data.String.CodeUnits as SCU
import Data.String.Pattern (Pattern(..))
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff, runAff_)
import Effect.Console as Console
import Effect.Exception (message)
import Effect.Ref (Ref)
import Effect.Ref as Ref
import Main.Options (EmissionMode(..), Options)
import Main.Options as Options
import Mu.Api (StatItem, WarmMuCache, emptyWarmMuCache)
import Mu.Module.Externs (decodeManifestWith)
import Purjs.Build.Metrics as Metrics
import Purjs.Frontend.MuHost as Host
import Purjs.Frontend.MuHost.Fs as HostFs
import Purjs.Frontend.Path (dedupPreserve, joinPath)
import Purjs.Frontend.Scope (DaemonWarmState, SpagoProject)

foreign import data DaemonServer :: Type
foreign import data DaemonConn :: Type
foreign import data DaemonLatch :: Type

type StartResult =
  { ok :: Boolean
  , alreadyRunning :: Boolean
  , message :: String
  }

type StopResult =
  { ok :: Boolean
  , wasRunning :: Boolean
  , message :: String
  }

type StatusResult =
  { running :: Boolean
  , message :: String
  }

type ClientBuildResult =
  { fallback :: Boolean
  , exitCode :: Int
  }

type BindServerResult =
  { ok :: Boolean
  , error :: String
  , server :: DaemonServer
  }

type DaemonReq =
  { kind :: String
  , cwd :: String
  , args :: Array String
  , conn :: DaemonConn
  }

type CaptureResult =
  { exitCode :: Int
  , stdout :: String
  , stderr :: String
  }

type LatchResult =
  { ok :: Boolean
  , error :: String
  }

foreign import isDaemonSupported :: Boolean
foreign import daemonEnvEnabled :: Effect Boolean
foreign import isInteractiveStderr :: Effect Boolean
foreign import exitProcessArena :: Effect Unit
foreign import currentWorkingDir :: Effect String
foreign import defaultSocketPath :: Effect String
foreign import daemonStart :: String -> Effect StartResult
foreign import daemonStop :: String -> Effect StopResult
foreign import daemonStatus :: String -> Effect StatusResult
foreign import daemonClientBuild :: String -> Array String -> Effect ClientBuildResult
foreign import daemonBind :: String -> Effect BindServerResult
foreign import daemonAccept :: DaemonServer -> Effect DaemonReq
foreign import daemonReplyStatus :: DaemonConn -> DaemonServer -> Int -> Effect Unit
foreign import daemonReplyStop :: DaemonConn -> Effect Unit
foreign import daemonReplyBuild :: DaemonConn -> Int -> String -> String -> Effect Unit
foreign import daemonCloseServer :: DaemonServer -> Effect Unit
foreign import runCapturedInDirImpl :: String -> (Unit -> Effect Int) -> Effect CaptureResult
foreign import newLatch :: Effect DaemonLatch
foreign import signalLatch :: DaemonLatch -> Boolean -> String -> Effect Unit
foreign import waitLatch :: DaemonLatch -> Effect LatchResult
foreign import exitWithCode :: Int -> Effect Unit

maxCachedWorkspaces :: Int
maxCachedWorkspaces = 4

type CachedWorkspace =
  { outScopeKey :: String
  , modKeys :: Array String
  , structPaths :: Array String
  , structStats :: Array StatItem
  , watchedPaths :: Array String
  , watchedStats :: Array StatItem
  , cachedProject :: Maybe SpagoProject
  , cachedStdout :: String
  , cachedStderr :: String
  , lastUsed :: Int
  }

type WarmMuEntry =
  { cache :: WarmMuCache
  , lastUsed :: Int
  }

-- | Block synchronously on an `Aff Unit` inside the daemon worker thread.
runAffSync :: Aff Unit -> Effect (Either String Unit)
runAffSync aff = do
  latch <- newLatch
  runAff_
    ( case _ of
        Right _ -> signalLatch latch false ""
        Left err -> signalLatch latch true (message err)
    )
    aff
  res <- waitLatch latch
  pure (if res.ok then Right unit else Left res.error)

-- | Client fast-path for `purjs --daemon ...`: strips `--daemon` / `--socket`
-- | flags, auto-starts the daemon if needed, streams stdout/stderr, and returns
-- | whether the caller should fall back to an in-process build.
runViaDaemonClient
  :: Maybe String -> Array String -> Effect { fallback :: Boolean, exitCode :: Int }
runViaDaemonClient mbSocket rawArgs
  | not isDaemonSupported = pure { fallback: true, exitCode: 0 }
  | otherwise = do
      sockPath <- resolveSocket mbSocket
      let forwarded = stripDaemonFlags rawArgs
      daemonClientBuild sockPath forwarded

-- | Dispatch `purjs daemon <start|stop|status|serve> [--socket <path>]`.
runDaemonCommand
  :: Effect Unit
  -> (Maybe (Ref DaemonWarmState) -> Options -> Effect Int)
  -> Array String
  -> Effect Unit
runDaemonCommand exitFailure runBuild rawTail =
  if not isDaemonSupported then do
    Console.error "[purjs] error: persistent daemon mode requires the native purjs-native binary"
    exitFailure
  else case parseDaemonSubcommand (Options.expandArgs rawTail) of
    Left err -> do
      Console.error ("[purjs] error: " <> err)
      exitFailure
    Right cmd -> do
      sockPath <- resolveSocket cmd.socket
      case cmd.action of
        "start" -> do
          res <- daemonStart sockPath
          if res.ok then Console.log res.message
          else do
            Console.error ("[purjs] error: " <> res.message)
            exitFailure
        "stop" -> do
          res <- daemonStop sockPath
          if res.ok then Console.log res.message
          else do
            Console.error ("[purjs] error: " <> res.message)
            exitFailure
        "status" -> do
          res <- daemonStatus sockPath
          Console.log res.message
          when (not res.running) exitFailure
        "serve" ->
          runServe exitFailure runBuild sockPath
        other -> do
          Console.error ("[purjs] error: unknown daemon action: " <> other)
          exitFailure

runServe
  :: Effect Unit
  -> (Maybe (Ref DaemonWarmState) -> Options -> Effect Int)
  -> String
  -> Effect Unit
runServe exitFailure runBuild sockPath = do
  exitProcessArena
  bindRes <- daemonBind sockPath
  if not bindRes.ok then do
    Console.error ("[purjs] error: " <> bindRes.error)
    exitFailure
  else do
    cacheRef <- Ref.new (Map.empty :: Map String CachedWorkspace)
    warmRef <- Ref.new (Map.empty :: Map String WarmMuEntry)
    tickRef <- Ref.new 0
    serveLoop bindRes.server cacheRef warmRef tickRef runBuild

serveLoop
  :: DaemonServer
  -> Ref (Map String CachedWorkspace)
  -> Ref (Map String WarmMuEntry)
  -> Ref Int
  -> (Maybe (Ref DaemonWarmState) -> Options -> Effect Int)
  -> Effect Unit
serveLoop server cacheRef warmRef tickRef runBuild = do
  req <- daemonAccept server
  case req.kind of
    "eof" ->
      daemonCloseServer server
    "stop" -> do
      daemonReplyStop req.conn
      daemonCloseServer server
    "status" -> do
      wsCount <- Map.size <$> Ref.read cacheRef
      daemonReplyStatus req.conn server wsCount
      serveLoop server cacheRef warmRef tickRef runBuild
    "build" -> do
      reply <- handleBuildRequest cacheRef warmRef tickRef runBuild req.cwd req.args
      daemonReplyBuild req.conn reply.exitCode reply.stdout reply.stderr
      serveLoop server cacheRef warmRef tickRef runBuild
    _ ->
      serveLoop server cacheRef warmRef tickRef runBuild

handleBuildRequest
  :: Ref (Map String CachedWorkspace)
  -> Ref (Map String WarmMuEntry)
  -> Ref Int
  -> (Maybe (Ref DaemonWarmState) -> Options -> Effect Int)
  -> String
  -> Array String
  -> Effect CaptureResult
handleBuildRequest cacheRef warmRef tickRef runBuild cwd rawArgs = do
  t0 <- Metrics.now
  let expanded = Options.expandArgs rawArgs
  case Options.parseOptions expanded of
    Left err ->
      pure { exitCode: 1, stdout: "", stderr: "[purjs] error: " <> err <> "\n" }
    Right options -> do
      let
        absOut = resolveAgainst cwd options.outputDir
        outScopeKey = cwd <> "\x00" <> absOut
        bKey = buildKey cwd absOut options
        eligibleNoOp =
          not options.forceBuild
            && not options.noCache
            && not options.fromCoreFn
            && not options.profileBuild
            && not options.verbose
      mbPrev <-
        if options.noCache || options.fromCoreFn then pure Nothing
        else Map.lookup bKey <$> Ref.read cacheRef
      hitOk <- case mbPrev of
        Just entry | eligibleNoOp -> do
          curStats <- HostFs.statFilesPar entry.watchedPaths
          pure (statsMatch entry.watchedStats curStats)
        _ -> pure false
      case mbPrev of
        Just entry | hitOk -> do
          tick <- Ref.modify (_ + 1) tickRef
          Ref.modify_ (Map.insert bKey (entry { lastUsed = tick })) cacheRef
          Ref.modify_
            ( \wm -> case Map.lookup outScopeKey wm of
                Just w -> Map.insert outScopeKey (w { lastUsed = tick }) wm
                Nothing -> wm
            )
            warmRef
          t1 <- Metrics.now
          let
            timingLine =
              if options.quiet then ""
              else "[purjs] backend total: " <> show (Int.round (t1 - t0)) <> " ms\n"
          pure
            { exitCode: 0
            , stdout: entry.cachedStdout
            , stderr: entry.cachedStderr <> timingLine
            }
        _ -> do
          let manifestPath = joinPath (joinPath absOut ".mu-cache") "manifest.txt"
          manifestExists <- Host.fileExists manifestPath
          canReusePaths <- case mbPrev of
            Just prev
              | manifestExists && not options.forceBuild && not (Array.null prev.structPaths) -> do
                  curStruct <- HostFs.statFilesPar prev.structPaths
                  pure (statsMatch prev.structStats curStruct)
            _ -> pure false
          -- Evict any stale entries sharing this output directory before building.
          Ref.modify_ (evictOutScope outScopeKey) cacheRef
          reqWarmRef <-
            if options.noCache || options.fromCoreFn then
              pure Nothing
            else do
              warmMap <- Ref.read warmRef
              let
                initWarm =
                  if options.forceBuild || not manifestExists then emptyWarmMuCache
                  else case Map.lookup outScopeKey warmMap of
                    Just e -> e.cache
                    Nothing -> emptyWarmMuCache
                initProj = case mbPrev of
                  Just prev | canReusePaths -> prev.cachedProject
                  _ -> Nothing
              Just <$> Ref.new { muCache: Just initWarm, project: initProj }
          captured <- runCapturedInDirImpl cwd (\_ -> runBuild reqWarmRef options)
          when (captured.exitCode == 0 && not options.noCache && not options.fromCoreFn) do
            tick <- Ref.modify (_ + 1) tickRef
            warmOut <- case reqWarmRef of
              Just r -> do
                ws <- Ref.read r
                case ws.muCache of
                  Just updated ->
                    Ref.modify_
                      ( enforceLruCap maxCachedWorkspaces <<< Map.insert outScopeKey
                          { cache: updated, lastUsed: tick }
                      )
                      warmRef
                  Nothing -> pure unit
                pure
                  { proj: ws.project, modKeys: map (map _.modKey <<< _.manifestEntries) ws.muCache }
              Nothing -> pure { proj: Nothing, modKeys: Nothing }
            mbSnapshot <- case mbPrev, warmOut.modKeys of
              Just prev, Just newKeys | canReusePaths && newKeys == prev.modKeys -> do
                newStats <- HostFs.statFilesPar prev.watchedPaths
                pure $ Just
                  ( prev
                      { watchedStats = newStats
                      , cachedProject = warmOut.proj
                      , cachedStdout = captured.stdout
                      , cachedStderr = stripTimingFooter captured.stderr
                      , lastUsed = tick
                      }
                  )
              _, _ -> snapshotWorkspace cwd absOut options warmOut.proj tick captured
            case mbSnapshot of
              Just entry ->
                Ref.modify_ (enforceLruCap maxCachedWorkspaces <<< Map.insert bKey entry) cacheRef
              Nothing -> pure unit
          pure captured

snapshotWorkspace
  :: String
  -> String
  -> Options
  -> Maybe SpagoProject
  -> Int
  -> CaptureResult
  -> Effect (Maybe CachedWorkspace)
snapshotWorkspace cwd absOut options mbProj tick captured = do
  let manifestPath = joinPath (joinPath absOut ".mu-cache") "manifest.txt"
  mRes <- Host.readTextFile manifestPath
  if not mRes.ok then pure Nothing
  else case decodeManifestWith Host.muHost.perf mRes.value of
    Left _ -> pure Nothing
    Right entries ->
      if Array.null entries then pure Nothing
      else do
        let
          useSpago = options.spagoMode || Array.null options.sources
          manifestFiles =
            if useSpago then
              [ resolveAgainst cwd "spago.yaml"
              , resolveAgainst cwd "spago.lock"
              ]
            else []
          pursPaths = map (\e -> resolveAgainst cwd e.sourcePath) entries
          localDirs = collectLocalWatchPaths cwd useSpago options.spagoTest options.sources mbProj
            pursPaths
          companionJsCandidates = Array.mapMaybe pursToJsPath pursPaths
        compStats <-
          if Array.null companionJsCandidates then pure []
          else HostFs.statFilesPar companionJsCandidates
        let
          existingCompJs = Array.mapMaybe (\s -> if s.exists then Just s.path else Nothing)
            compStats
        ffiDirPaths <- pure (map (resolveAgainst cwd) (Array.filter (_ /= "") options.ffiDirs))
        ffiJsPaths <-
          if Array.null ffiDirPaths then pure []
          else Host.expandGlobs (map (\d -> joinPath d "**/*.js") ffiDirPaths)
        let
          ffiSubDirs = Array.concatMap (\d -> Array.concatMap (ancestorDirs d) ffiJsPaths)
            ffiDirPaths
          firstMod = map _.modKey (Array.head entries)
          lastMod = map _.modKey (Array.last entries)
          rootVerifyList = Array.catMaybes [ options.mainModule ] <> options.extraRoots
          mainVerify = Array.concatMap
            ( \m ->
                let
                  mDir = joinPath absOut m
                in
                  [ joinPath mDir "index.js"
                  , joinPath mDir "main.mjs"
                  , joinPath mDir "main.bundle.mjs"
                  ] <> (if options.sourceMaps then [ joinPath mDir "index.js.map" ] else [])
            )
            rootVerifyList
          modSamples = Array.catMaybes
            [ map (\k -> joinPath (joinPath absOut k) "index.js") firstMod
            , map (\k -> joinPath (joinPath absOut k) "index.js") lastMod
            ]
          outVerify =
            [ absOut
            , joinPath absOut "package.json"
            , manifestPath
            ]
              <>
                ( if options.devMode then [ joinPath absOut ".purjs-dev-stamp" ]
                  else [ joinPath (joinPath absOut ".purjs-cache") "meta-index-v1.bin" ]
                )
              <> mainVerify
              <> modSamples
          structPaths = dedupPreserve
            ( manifestFiles <> localDirs <> ffiDirPaths <> ffiSubDirs <> existingCompJs <>
                ffiJsPaths
            )
          watchedPaths = dedupPreserve (structPaths <> pursPaths <> outVerify)
        watchedStats <- HostFs.statFilesPar watchedPaths
        let structStats = Array.take (Array.length structPaths) watchedStats
        pure $ Just
          { outScopeKey: cwd <> "\x00" <> absOut
          , modKeys: map _.modKey entries
          , structPaths
          , structStats
          , watchedPaths
          , watchedStats
          , cachedProject: mbProj
          , cachedStdout: captured.stdout
          , cachedStderr: stripTimingFooter captured.stderr
          , lastUsed: tick
          }

enforceLruCap
  :: forall r. Int -> Map String { lastUsed :: Int | r } -> Map String { lastUsed :: Int | r }
enforceLruCap cap cache =
  if Map.size cache <= cap then cache
  else case findOldest (Map.toUnfoldable cache :: Array (Tuple String { lastUsed :: Int | r })) of
    Nothing -> cache
    Just oldestKey -> enforceLruCap cap (Map.delete oldestKey cache)
  where
  findOldest entries =
    map _.key $ foldl
      ( \acc (Tuple k v) -> case acc of
          Nothing -> Just { key: k, used: v.lastUsed }
          Just best -> if v.lastUsed < best.used then Just { key: k, used: v.lastUsed } else acc
      )
      Nothing
      entries

evictOutScope :: String -> Map String CachedWorkspace -> Map String CachedWorkspace
evictOutScope scopeKey cache =
  foldl
    (\acc (Tuple k v) -> if v.outScopeKey == scopeKey then acc else Map.insert k v acc)
    Map.empty
    (Map.toUnfoldable cache :: Array (Tuple String CachedWorkspace))

statsMatch :: Array StatItem -> Array StatItem -> Boolean
statsMatch a b =
  Array.length a == Array.length b && go 0 (Array.length a)
  where
  go i n
    | i >= n = true
    | otherwise = case Array.index a i, Array.index b i of
        Just x, Just y ->
          x.exists == y.exists && x.mtimeNs == y.mtimeNs && x.size == y.size && go (i + 1) n
        _, _ -> false

stripTimingFooter :: String -> String
stripTimingFooter s =
  let
    lines = String.split (Pattern "\n") s
    filtered = Array.filter
      (\l -> not (SCU.take 22 l == "[purjs] backend total:"))
      lines
    joined = String.joinWith "\n" filtered
  in
    if joined == "" || joined == "\n" then "" else joined

buildKey :: String -> String -> Options -> String
buildKey cwd absOut opts =
  String.joinWith "\x1f"
    [ cwd
    , absOut
    , if opts.devMode then "dev" else "rel"
    , case opts.emission of
        EmitModular -> "mod"
        EmitModularAndBundle -> "mod+bun"
        EmitBundleOnly -> "bun"
    , if opts.sourceMaps then "sm1" else "sm0"
    , if opts.spagoMode then "sp1" else "sp0"
    , if opts.spagoTest then "st1" else "st0"
    , fromMaybe "" opts.spagoPackage
    , String.joinWith "\x1e" opts.sources
    , String.joinWith "\x1e" opts.ffiDirs
    , fromMaybe "" opts.mainModule
    , String.joinWith "," (Array.sort opts.extraRoots)
    , if opts.emitTcorefn then "tc1" else "tc0"
    , if opts.strictWarnings then "sw1" else "sw0"
    , String.joinWith "," (Array.sort opts.censorCodes)
    , if opts.jsonErrors then "je1" else "je0"
    , show opts.rewriteLimit
    ]

resolveSocket :: Maybe String -> Effect String
resolveSocket = case _ of
  Just s | s /= "" -> pure s
  _ -> defaultSocketPath

parseDaemonSubcommand :: Array String -> Either String { action :: String, socket :: Maybe String }
parseDaemonSubcommand args = case Array.uncons args of
  Nothing -> Left "missing daemon action (expected: start, stop, status)"
  Just { head: action, tail } -> do
    sock <- parseFlags 0 Nothing tail
    pure { action, socket: sock }
  where
  parseFlags i sock arr
    | i >= Array.length arr = Right sock
    | otherwise = case Array.index arr i of
        Nothing -> Right sock
        Just "--socket" -> case Array.index arr (i + 1) of
          Just v | v /= "" -> parseFlags (i + 2) (Just v) arr
          _ -> Left "Missing value for --socket"
        Just other -> Left ("Unknown daemon option: " <> other)

stripDaemonFlags :: Array String -> Array String
stripDaemonFlags args = go 0 []
  where
  n = Array.length args
  go i acc
    | i >= n = acc
    | otherwise = case Array.index args i of
        Nothing -> acc
        Just "--daemon" -> go (i + 1) acc
        Just "--no-daemon" -> go (i + 1) acc
        Just "--socket" -> go (i + 2) acc
        Just a | SCU.take 9 a == "--socket=" -> go (i + 1) acc
        Just a -> go (i + 1) (Array.snoc acc a)

resolveAgainst :: String -> String -> String
resolveAgainst cwd p
  | SCU.take 1 p == "/" = p
  | p == "." || p == "" = cwd
  | SCU.take 2 p == "./" = joinPath cwd (SCU.drop 2 p)
  | otherwise = joinPath cwd p

parentDirOf :: String -> Maybe String
parentDirOf p = case String.lastIndexOf (Pattern "/") p of
  Nothing -> Nothing
  Just idx | idx <= 0 -> Nothing
  Just idx -> Just (SCU.take idx p)

isUnderRoot :: String -> String -> Boolean
isUnderRoot root path =
  let
    prefix = if SCU.takeRight 1 root == "/" then root else root <> "/"
  in
    SCU.take (SCU.length prefix) path == prefix

ancestorDirs :: String -> String -> Array String
ancestorDirs root path =
  if isUnderRoot root path then go path []
  else case parentDirOf path of
    Nothing -> []
    Just par -> [ par ]
  where
  go cur acc = case parentDirOf cur of
    Nothing -> acc
    Just par ->
      if par == root then
        if Array.null acc then [ par ] else acc
      else if isUnderRoot root par then
        go par (Array.snoc acc par)
      else
        Array.snoc acc par

globStaticRoot :: String -> String -> Maybe String
globStaticRoot cwd pat =
  let
    cut = foldl minMaybe Nothing
      [ String.indexOf (Pattern "*") pat
      , String.indexOf (Pattern "?") pat
      , String.indexOf (Pattern "[") pat
      ]
  in
    case cut of
      Nothing -> parentDirOf (resolveAgainst cwd pat)
      Just i ->
        let
          prefix = trimSlash (SCU.take i pat)
        in
          if prefix == "" then Just cwd else Just (resolveAgainst cwd prefix)
  where
  minMaybe Nothing x = x
  minMaybe x Nothing = x
  minMaybe (Just a) (Just b) = Just (min a b)

  trimSlash s =
    if SCU.length s > 1 && SCU.takeRight 1 s == "/" then trimSlash (SCU.dropRight 1 s)
    else s

collectLocalWatchPaths
  :: String
  -> Boolean
  -> Boolean
  -> Array String
  -> Maybe SpagoProject
  -> Array String
  -> Array String
collectLocalWatchPaths cwd useSpago spagoTest sources mbProj pursPaths =
  let
    globRoots = Array.mapMaybe (globStaticRoot cwd) sources
    pkgLocalDirs = case mbProj of
      Nothing -> []
      Just proj ->
        Array.mapMaybe
          (\d -> if isSpagoCachePath d then Nothing else Just (resolveAgainst cwd d))
          proj.packageDirs
    pkgWatch = Array.concatMap
      ( \d ->
          [ joinPath d "spago.yaml", joinPath d "src" ]
            <> (if spagoTest then [ joinPath d "test" ] else [])
            <> (if d == cwd then [] else ancestorDirs cwd d)
      )
      pkgLocalDirs
    defaultRoots =
      (if useSpago then [ resolveAgainst cwd "src" ] else [])
        <> (if spagoTest then [ resolveAgainst cwd "test" ] else [])
    localRoots = dedupPreserve (globRoots <> pkgLocalDirs)
    pursDirs = Array.concatMap
      ( \p ->
          if isSpagoCachePath p then []
          else
            ancestorDirs cwd p
              <> Array.concatMap (\r -> if isUnderRoot r p then ancestorDirs r p else []) localRoots
      )
      pursPaths
  in
    dedupPreserve (pursDirs <> defaultRoots <> globRoots <> pkgWatch)

isSpagoCachePath :: String -> Boolean
isSpagoCachePath p =
  String.contains (Pattern "/.spago/") p || SCU.take 7 p == ".spago/"

pursToJsPath :: String -> Maybe String
pursToJsPath p =
  if SCU.takeRight 5 p == ".purs" then Just (SCU.dropRight 5 p <> ".js")
  else Nothing
