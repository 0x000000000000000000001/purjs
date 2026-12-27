-- | Observation-driven persistent modular disk cache (v2) with early cutoff
-- | for purjs (works identically on native Rust and Node.js hosts).
module Purjs.Build.ModuleCache
  ( CacheContext
  , ModuleInput
  , CacheSession
  , LoadedEntry
  , OwnerExports
  , PreloadedBuild
  , FreshSaveInput
  , cacheCorruptMarker
  , prepareCacheSession
  , preloadBuild
  , publishOwnerMeta
  , publishOwnerImplHashes
  , publishOwnerDictHashes
  , publishOwnerArities
  , publishOwnerCtorsHash
  , markOwnerPublished
  , validateCandidate
  , loadCachedImpls
  , loadCachedDicts
  , loadCachedJsOrFail
  , recordDiskStat
  , flushCacheIndex
  , storeFreshModules
  , collectExternalRefs
  , collectDictExternalMods
  , collectSingleDictExternalVars
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NEA
import Data.Either (Either(..))
import Data.Foldable (all, foldM, foldl)
import Data.List (List(..))
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, isJust, isNothing, maybe)
import Data.Newtype (unwrap)
import Data.Set (Set)
import Data.Set as Set
import Data.String as String
import Data.Traversable (for_, traverse)
import Data.Tuple (Tuple(..))
import Effect (Effect, foreachE)
import Effect.Console as Console
import Effect.Exception (error, throwException)
import Effect.Ref as Ref
import Purjs.Build.CacheBin as Bin
import Purjs.Build.CacheWire
  ( CachedImplSection
  , CachedJs
  , CachedMeta
  , EncodedImplSection
  , ImplHash
  , ReadArity
  , ReadImpl
  , ReadOwnerHash
  , ctorsToRecords
  , decodeFnConv
  , decodeImplSection
  , decodeJs
  , decodeMeta
  , emptyHeaderModule
  , encodeAndHashImplSection
  , encodeFnConv
  , encodeJs
  , encodeMeta
  , hashCtorRecords
  , recordsToCtors
  )
import Purjs.Build.CacheWire.IntSafe (IntSafeWire, decodeIntSafe, hashOwnerSummary)
import Purjs.Build.Parallel as Parallel
import Purjs.CodeGen.Convert (CtorMetaMap, FnArityMap)
import Purjs.JsPass.IntArrayOpt.Analyze (ExtSafeMap)
import Purjs.Printer (BundleBlock)
import Purjs.TastPass.StaticSpec.Support (StaticDict, StaticDicts)
import PureScript.Backend.Optimizer.Convert (BackendImplementations, BackendModule)
import PureScript.Backend.Optimizer.CoreFn
  ( Ident(..)
  , Literal(..)
  , ModuleName(..)
  , Prop(..)
  , Qualified(..)
  )
import PureScript.Backend.Optimizer.Observation as Observation
import PureScript.Backend.Optimizer.Semantics
  ( EvalRef(..)
  , InlineDirectiveMap
  , NeutralExpr(..)
  )
import PureScript.Backend.Optimizer.Semantics as Semantics
import PureScript.Backend.Optimizer.Syntax
  ( BackendAccessor(..)
  , BackendEffect(..)
  , BackendOperator(..)
  , BackendOperator1(..)
  , BackendSyntax(..)
  , Pair(..)
  )

cacheCorruptMarker :: String
cacheCorruptMarker = "__PURJS_MODULE_CACHE_CORRUPT__"

dictOwnerPrefix :: String
dictOwnerPrefix = "$dict:"

ctorOwnerPrefix :: String
ctorOwnerPrefix = "$ctor:"

pubOwnerPrefix :: String
pubOwnerPrefix = "$pub:"

type CacheContext =
  { purjsVersion :: String
  , outputDir :: String
  , emitModular :: Boolean
  , emitBundle :: Boolean
  , sourceMaps :: Boolean
  , rewriteLimit :: Int
  , devMode :: Boolean
  , directivesHash :: String
  , baseDirectives :: InlineDirectiveMap
  , verifiedContracts :: Set ModuleName
  , pureFfiHash :: String
  }

type ModuleInput =
  { name :: String
  , coreFnDigest :: String
  , foreignSha :: String
  , hasForeign :: Boolean
  , dependencies :: Array String
  }

type CacheSession =
  { directory :: String
  , outputDir :: String
  , emitModular :: Boolean
  , emitBundle :: Boolean
  , sourceMaps :: Boolean
  , devMode :: Boolean
  , baseDirectives :: InlineDirectiveMap
  , selfKeys :: Map String String
  , orderedNames :: Array String
  , indexByName :: Map String Int
  , recordSummary :: { hits :: Int, misses :: Int, stores :: Int } -> Effect Unit
  , report :: Effect Unit
  }

type LoadedEntry =
  { name :: String
  , selfKey :: String
  , meta :: CachedMeta
  , diskOk :: Boolean
  }

type OwnerExports =
  { ctors :: CtorMetaMap
  , ctorsHash :: String
  , arities :: FnArityMap
  , intSafe :: ExtSafeMap
  , hasDicts :: Boolean
  , loadDicts :: Effect StaticDicts
  }

type PreloadedBuild =
  { index :: Bin.CacheIndex
  , live :: Bin.LiveState
  , implMemo :: Bin.ImplMemo
  , ownerExports :: Bin.OwnerStore OwnerExports
  , loaded :: Map String LoadedEntry
  , restoredHeaders :: Map String BackendModule
  , candidates :: Map String LoadedEntry
  , schedulingHints :: Map String (Array String)
  , provenHits :: Set String
  }

type FreshSaveInput =
  { name :: String
  , backend :: BackendModule
  , ctors :: CtorMetaMap
  , arities :: FnArityMap
  , intSafe :: IntSafeWire
  , exportedDicts :: StaticDicts
  , runtimeHelpers :: Array String
  , hasForeign :: Boolean
  , foreignSha :: String
  , modularJs :: Maybe String
  , modularSha :: String
  , sourceMap :: Maybe String
  , sourceMapSha :: String
  , bundleBlock :: Maybe BundleBlock
  , encodedImpl :: Maybe EncodedImplSection
  , reads :: Maybe Observation.Reads
  , readArities :: Array ReadArity
  , readCtors :: Array ReadOwnerHash
  , dictReadTargets :: Array (Qualified Ident)
  }

prepareCacheSession
  :: CacheContext -> Array ModuleInput -> Effect (Maybe CacheSession)
prepareCacheSession ctx inputs = case planSelfKeys ctx inputs of
  Left reason -> Console.error ("[purjs] cache disabled: " <> reason) *> pure Nothing
  Right planned -> do
    summaryRef <- Ref.new Nothing
    let
      report = Ref.read summaryRef >>= case _ of
        Nothing -> pure unit
        Just s -> Console.error $ "[purjs] cache: " <> show s.hits <> " hits, "
          <> show s.misses
          <> " misses, "
          <> show s.stores
          <> " stores"
    pure $ Just
      { directory: ctx.outputDir <> "/.purjs-cache"
      , outputDir: ctx.outputDir
      , emitModular: ctx.emitModular
      , emitBundle: ctx.emitBundle
      , sourceMaps: ctx.sourceMaps
      , devMode: ctx.devMode
      , baseDirectives: ctx.baseDirectives
      , selfKeys: planned.selfKeys
      , orderedNames: planned.orderedNames
      , indexByName: planned.indexByName
      , recordSummary: \s -> Ref.write (Just s) summaryRef
      , report
      }

planSelfKeys
  :: CacheContext
  -> Array ModuleInput
  -> Either String
       { orderedNames :: Array String
       , indexByName :: Map String Int
       , selfKeys :: Map String String
       }
planSelfKeys ctx modules = do
  names <- foldl addUnique (Right Map.empty) (Array.mapWithIndex Tuple modules)
  let contextKey = hashContext ctx
  selfKeys <- checkAndHash names contextKey 0 Map.empty
  pure { orderedNames: map _.name modules, indexByName: names, selfKeys }
  where
  n = Array.length modules
  addUnique acc (Tuple i m) = do
    seen <- acc
    if m.name == "" || Map.member m.name seen then
      Left ("Empty or duplicate cache module: " <> m.name)
    else Right (Map.insert m.name i seen)
  checkAndHash names contextKey i acc
    | i >= n = Right acc
    | otherwise = case Array.index modules i of
        Nothing -> Right acc
        Just m ->
          let
            ds = Set.toUnfoldable $ Set.delete m.name (Set.fromFoldable m.dependencies)
          in
            case Array.find (\d -> maybe false (_ >= i) (Map.lookup d names)) ds of
              Just bad -> Left ("Cache dependency " <> bad <> " must precede " <> m.name)
              Nothing ->
                checkAndHash names contextKey (i + 1)
                  (Map.insert m.name (hashSelfKey contextKey m ds) acc)

hashContext :: CacheContext -> String
hashContext ctx =
  let
    contractsStr = String.joinWith ","
      (Array.sort (map unwrap (Set.toUnfoldable ctx.verifiedContracts :: Array ModuleName)))
  in
    Bin.sha256Utf8 $ String.joinWith "\x00"
      [ "purjs/module-cache-v4"
      , ctx.purjsVersion
      , show ctx.rewriteLimit
      , show ctx.devMode
      , show ctx.emitModular
      , show ctx.emitBundle
      , show ctx.sourceMaps
      , ctx.directivesHash
      , contractsStr
      , ctx.pureFfiHash
      ]

hashSelfKey :: String -> ModuleInput -> Array String -> String
hashSelfKey contextKey m deps =
  Bin.sha256Utf8 $ String.joinWith "\x00"
    [ contextKey
    , m.name
    , m.coreFnDigest
    , if m.hasForeign then "foreign:" <> m.foreignSha else "none"
    , String.joinWith "," deps
    ]

metaSupportsEmission :: CacheSession -> CachedMeta -> Boolean
metaSupportsEmission s m =
  (not s.emitModular || (m.hasModular && m.modularSha /= ""))
    && (not s.sourceMaps || not s.emitModular || (m.hasSourceMap && m.sourceMapSha /= ""))
    && (not s.emitBundle || m.hasBundle)

preloadBuild :: Int -> CacheSession -> Effect PreloadedBuild
preloadBuild jobs session = do
  index <- Bin.openCacheIndex session.directory session.outputDir
  live <- Bin.newLiveState
  implMemo <- Bin.newImplMemo
  ownerExports <- Bin.newOwnerStore
  entries <- Parallel.parMapEffect jobs (loadOne index) session.orderedNames
  let loaded = Map.fromFoldable (Array.mapMaybe (\mb -> map (\e -> Tuple e.name e) mb) entries)
  promotePrefix session index live implMemo ownerExports loaded
  where
  loadOne index name = case Map.lookup name session.selfKeys of
    Nothing -> pure Nothing
    Just selfKey -> do
      bytes <- Bin.loadCacheMetaIndexed index session.directory selfKey name
      mbMeta <- decodeMeta bytes
      case mbMeta of
        Just meta | meta.moduleName == name && metaSupportsEmission session meta -> do
          diskOk <-
            if session.emitModular && not session.emitBundle then do
              jsOk <- Bin.fileMatchesSha256Indexed index session.outputDir (name <> "/index.js")
                meta.modularSha
              if not jsOk then pure false
              else do
                smOk <-
                  if not session.sourceMaps then pure true
                  else Bin.fileMatchesSha256Indexed index session.outputDir
                    (name <> "/index.js.map")
                    meta.sourceMapSha
                if not smOk then pure false
                else if not meta.hasForeign then pure true
                else Bin.fileMatchesSha256Indexed index session.outputDir (name <> "/foreign.js")
                  meta.foreignSha
            else pure false
          pure (Just { name, selfKey, meta, diskOk })
        _ -> pure Nothing

promotePrefix
  :: CacheSession
  -> Bin.CacheIndex
  -> Bin.LiveState
  -> Bin.ImplMemo
  -> Bin.OwnerStore OwnerExports
  -> Map String LoadedEntry
  -> Effect PreloadedBuild
promotePrefix session index live implMemo ownerExports loaded =
  go 0
    { proven: Set.empty
    , headers: Map.empty
    , candidates: Map.empty
    , hints: Map.empty
    }
  where
  n = Array.length session.orderedNames
  go idx acc
    | idx >= n = pure
        { index
        , live
        , implMemo
        , ownerExports
        , loaded
        , restoredHeaders: acc.headers
        , candidates: acc.candidates
        , schedulingHints: acc.hints
        , provenHits: acc.proven
        }
    | otherwise = case Array.index session.orderedNames idx of
        Nothing -> go (idx + 1) acc
        Just name -> case Map.lookup name loaded of
          Nothing -> go (idx + 1) acc
          Just entry -> do
            ok <- canProvePrefix session live acc.proven idx entry.meta
            if ok then do
              publishOwnerMeta live ownerExports (mkLazyDictsLoader session implMemo entry)
                entry.meta
              Bin.recordHit live name
              go (idx + 1)
                ( acc
                    { proven = Set.insert name acc.proven
                    , headers =
                        Map.insert name (emptyHeaderModule (ModuleName name) entry.meta.directives)
                          acc.headers
                    }
                )
            else
              go (idx + 1)
                ( acc
                    { candidates = Map.insert name entry acc.candidates
                    , hints = Map.insert name (candidateOwners entry.meta) acc.hints
                    }
                )

mkLazyDictsLoader :: CacheSession -> Bin.ImplMemo -> LoadedEntry -> Effect StaticDicts
mkLazyDictsLoader session implMemo entry =
  if Array.null entry.meta.dictHashes then pure Map.empty
  else _.exportedDicts <$> loadSection2Memo session implMemo entry

canProvePrefix
  :: CacheSession
  -> Bin.LiveState
  -> Set String
  -> Int
  -> CachedMeta
  -> Effect Boolean
canProvePrefix session live proven idx meta =
  if not (all checkDir meta.readDirectives) then pure false
  else do
    implsOk <- checkImpls 0
    if not implsOk then pure false
    else do
      aritiesOk <- checkArities 0
      if not aritiesOk then pure false
      else do
        ctorsOk <- checkCtors 0
        if not ctorsOk then pure false
        else checkDicts 0
  where
  isEarlier owner = maybe false (_ < idx) (Map.lookup owner session.indexByName)
  checkDir rd
    | isEarlier rd.owner = Set.member rd.owner proven
    | otherwise =
        let
          ref = EvalExtern (Qualified (Just (ModuleName rd.owner)) (Ident rd.ident))
        in
          Semantics.lookupDirective ref session.baseDirectives == rd.expected
  checkImpls i = case Array.index meta.readImpls i of
    Nothing -> pure true
    Just ri ->
      if isEarlier ri.owner then
        if Set.member ri.owner proven then do
          h <- Bin.lookupImplHash live ri.owner ri.ident
          if h == ri.expectedHash then checkImpls (i + 1) else pure false
        else pure false
      else if ri.expectedHash == "" then checkImpls (i + 1)
      else pure false
  checkArities i = case Array.index meta.readArities i of
    Nothing -> pure true
    Just ra ->
      if isEarlier ra.owner then
        if Set.member ra.owner proven then do
          ok <- Bin.checkOwnerArity live ra.owner ra.key (isJust ra.expected)
            (fromMaybe 0 ra.expected)
          if ok then checkArities (i + 1) else pure false
        else pure false
      else if isNothing ra.expected then checkArities (i + 1)
      else pure false
  checkCtors i = case Array.index meta.readCtors i of
    Nothing -> pure true
    Just rc ->
      if isEarlier rc.owner then
        if Set.member rc.owner proven then do
          h <- Bin.lookupImplHash live (ctorOwnerPrefix <> rc.owner) ""
          if h == rc.expectedHash then checkCtors (i + 1) else pure false
        else pure false
      else if rc.expectedHash == "" then checkCtors (i + 1)
      else pure false
  checkDicts i = case Array.index meta.readDicts i of
    Nothing -> pure true
    Just rd ->
      if isEarlier rd.owner then
        if Set.member rd.owner proven then do
          h <- Bin.lookupImplHash live (dictOwnerPrefix <> rd.owner) rd.ident
          if h == rd.expectedHash then checkDicts (i + 1) else pure false
        else pure false
      else if rd.expectedHash == "" then checkDicts (i + 1)
      else pure false

candidateOwners :: CachedMeta -> Array String
candidateOwners meta =
  Array.nub
    ( map _.owner meta.readImpls
        <> map _.owner meta.readDirectives
        <> map _.owner meta.readArities
        <> map _.owner meta.readCtors
        <> map _.owner meta.readDicts
    )

publishOwnerMeta
  :: Bin.LiveState
  -> Bin.OwnerStore OwnerExports
  -> Effect StaticDicts
  -> CachedMeta
  -> Effect Unit
publishOwnerMeta live ownerExports loadDicts meta = do
  let
    owner = meta.moduleName
    mn = ModuleName owner
    ctorsMap = recordsToCtors mn meta.ctors
    aritiesMap = Map.fromFoldable $
      map (\(Tuple k v) -> Tuple (Qualified (Just mn) (Ident k)) (decodeFnConv v))
        (Map.toUnfoldable meta.arities :: Array _)
  publishOwnerImplHashes live owner meta.implHashes
  publishOwnerDictHashes live owner meta.dictHashes
  publishOwnerCtorsHash live owner meta.ctorsHash
  publishOwnerArities live owner meta.arities
  Bin.putOwner ownerExports owner
    { ctors: ctorsMap
    , ctorsHash: meta.ctorsHash
    , arities: aritiesMap
    , intSafe: decodeIntSafe mn meta.intSafe
    , hasDicts: not (Array.null meta.dictHashes)
    , loadDicts
    }
  markOwnerPublished live owner

publishOwnerImplHashes :: Bin.LiveState -> String -> Array ImplHash -> Effect Unit
publishOwnerImplHashes live owner hashes =
  Bin.setOwnerImplHashes live owner (map _.ident hashes) (map _.hash hashes)

publishOwnerDictHashes :: Bin.LiveState -> String -> Array ImplHash -> Effect Unit
publishOwnerDictHashes live owner hashes =
  Bin.setOwnerImplHashes live (dictOwnerPrefix <> owner) (map _.ident hashes) (map _.hash hashes)

publishOwnerCtorsHash :: Bin.LiveState -> String -> String -> Effect Unit
publishOwnerCtorsHash live owner hash =
  Bin.setOwnerImplHashes live (ctorOwnerPrefix <> owner) [ "" ] [ hash ]

publishOwnerArities :: Bin.LiveState -> String -> Map String Int -> Effect Unit
publishOwnerArities live owner arities =
  Bin.setOwnerArities live owner (map (\(Tuple k _) -> k) pairs) (map (\(Tuple _ v) -> v) pairs)
  where
  pairs = Map.toUnfoldable arities :: Array (Tuple String Int)

markOwnerPublished :: Bin.LiveState -> String -> Effect Unit
markOwnerPublished live owner = Bin.recordHit live (pubOwnerPrefix <> owner)

isOwnerPublished :: Bin.LiveState -> String -> Effect Boolean
isOwnerPublished live owner = Bin.wasHit live (pubOwnerPrefix <> owner)

validateCandidate
  :: CacheSession
  -> PreloadedBuild
  -> Int
  -> ModuleName
  -> Observation.View
  -> Effect (Maybe BackendModule)
validateCandidate session preloaded curIdx modName view =
  case Map.lookup (unwrap modName) preloaded.candidates of
    Nothing -> pure Nothing
    Just entry -> do
      let
        name = entry.name
        meta = entry.meta
        isEarlier owner = maybe false (_ < curIdx) (Map.lookup owner session.indexByName)
        earlierOwners = Array.filter isEarlier (candidateOwners meta)
      awaitUnavailable view earlierOwners
      waiting <- view.pending
      if waiting then pure (Just (emptyHeaderModule modName meta.directives))
      else do
        allPub <- foldM (\ok o -> if ok then isOwnerPublished preloaded.live o else pure false) true
          earlierOwners
        if not allPub then pure Nothing
        else do
          matched <- verifyMetaReads preloaded.live view isEarlier meta
          waitingAfter <- view.pending
          if waitingAfter then pure (Just (emptyHeaderModule modName meta.directives))
          else if matched then do
            publishOwnerMeta preloaded.live preloaded.ownerExports
              (mkLazyDictsLoader session preloaded.implMemo entry)
              meta
            Bin.recordHit preloaded.live name
            pure (Just (emptyHeaderModule modName meta.directives))
          else pure Nothing

awaitUnavailable :: Observation.View -> Array String -> Effect Unit
awaitUnavailable view owners = do
  touchRef <- Ref.new 0
  for_ owners \owner ->
    unless (view.availableOwner owner) do
      let found = isJust (view.directive (Qualified (Just (ModuleName owner)) (Ident "")))
      Ref.modify_ (\c -> c + if found then 1 else 2) touchRef

verifyMetaReads
  :: Bin.LiveState -> Observation.View -> (String -> Boolean) -> CachedMeta -> Effect Boolean
verifyMetaReads live view isEarlier meta = do
  implsOk <- foldM checkImpl true meta.readImpls
  if not implsOk || not (all checkDir meta.readDirectives) then pure false
  else do
    aritiesOk <- foldM checkArity true meta.readArities
    if not aritiesOk then pure false
    else do
      ctorsOk <- foldM checkCtor true meta.readCtors
      if not ctorsOk then pure false
      else foldM checkDict true meta.readDicts
  where
  checkImpl false _ = pure false
  checkImpl true ri
    | isEarlier ri.owner = (_ == ri.expectedHash) <$> Bin.lookupImplHash live ri.owner ri.ident
    | otherwise = pure (ri.expectedHash == "")
  checkDir rd =
    view.directive (Qualified (Just (ModuleName rd.owner)) (Ident rd.ident)) == rd.expected
  checkArity false _ = pure false
  checkArity true ra
    | isEarlier ra.owner =
        Bin.checkOwnerArity live ra.owner ra.key (isJust ra.expected) (fromMaybe 0 ra.expected)
    | otherwise = pure (isNothing ra.expected)
  checkCtor false _ = pure false
  checkCtor true rc
    | isEarlier rc.owner =
        (_ == rc.expectedHash) <$> Bin.lookupImplHash live (ctorOwnerPrefix <> rc.owner) ""
    | otherwise = pure (rc.expectedHash == "")
  checkDict false _ = pure false
  checkDict true rd
    | isEarlier rd.owner =
        (_ == rd.expectedHash) <$> Bin.lookupImplHash live (dictOwnerPrefix <> rd.owner) rd.ident
    | otherwise = pure (rd.expectedHash == "")

loadSection2Memo :: CacheSession -> Bin.ImplMemo -> LoadedEntry -> Effect CachedImplSection
loadSection2Memo session implMemo entry =
  Bin.getOrLoad implMemo entry.name \_ -> do
    bytes <- Bin.loadCacheImpl session.directory entry.selfKey entry.name
    decodeImplSection bytes >>= case _ of
      Just sec -> pure sec
      Nothing -> do
        Bin.removeCacheFile session.directory entry.selfKey
        throwException (error cacheCorruptMarker)

loadCachedImpls :: CacheSession -> PreloadedBuild -> String -> Effect BackendImplementations
loadCachedImpls session preloaded ownerName = maybe
  (throwException (error ("Missing module cache entry for " <> ownerName)))
  (\entry -> _.implementations <$> loadSection2Memo session preloaded.implMemo entry)
  (Map.lookup ownerName preloaded.loaded)

loadCachedDicts :: CacheSession -> PreloadedBuild -> String -> Effect StaticDicts
loadCachedDicts session preloaded ownerName = maybe (pure Map.empty)
  (mkLazyDictsLoader session preloaded.implMemo)
  (Map.lookup ownerName preloaded.loaded)

loadCachedJsOrFail :: CacheSession -> LoadedEntry -> Effect CachedJs
loadCachedJsOrFail session entry = do
  bytes <- Bin.loadCacheJs session.directory entry.selfKey entry.name
  decodeJs bytes >>= case _ of
    Just js -> pure js
    Nothing -> do
      Bin.removeCacheFile session.directory entry.selfKey
      throwException (error cacheCorruptMarker)

recordDiskStat :: CacheSession -> PreloadedBuild -> String -> String -> Effect Unit
recordDiskStat session preloaded relPath sha =
  Bin.recordDiskStat preloaded.index session.outputDir relPath sha

flushCacheIndex :: CacheSession -> PreloadedBuild -> Effect Unit
flushCacheIndex session preloaded =
  let
    activeKeys = Array.mapMaybe (\n -> Map.lookup n session.selfKeys) session.orderedNames
    activeRelPaths = Array.concatMap
      ( \n ->
          [ n <> "/index.js", n <> "/foreign.js" ]
            <> if session.sourceMaps then [ n <> "/index.js.map" ] else []
      )
      session.orderedNames
  in
    Bin.flushCacheIndex preloaded.index session.directory activeKeys activeRelPaths

storeFreshModules
  :: Int -> CacheSession -> PreloadedBuild -> Array FreshSaveInput -> Effect Int
storeFreshModules jobs session preloaded fresh = do
  let missingEncoded = Array.filter (\item -> not (isJust item.encodedImpl)) fresh
  encodedMap <-
    if Array.null missingEncoded then pure Map.empty
    else do
      pairs <- Parallel.parMapEffect jobs encodeOne missingEncoded
      foreachE pairs \(Tuple name enc) -> do
        publishOwnerImplHashes preloaded.live name enc.implHashes
        publishOwnerDictHashes preloaded.live name enc.dictHashes
      pure (Map.fromFoldable pairs)
  Bin.freezeLiveState preloaded.live
  results <- Parallel.parMapEffect jobs (saveOne encodedMap) fresh
  pure (Array.length (Array.filter identity results))
  where
  encodeOne item =
    Tuple item.name <$> encodeAndHashImplSection item.backend.implementations item.exportedDicts

  saveOne encodedMap item = case Map.lookup item.name session.selfKeys of
    Nothing -> pure false
    Just selfKey -> do
      enc <- case item.encodedImpl of
        Just pre -> pure pre
        Nothing -> case Map.lookup item.name encodedMap of
          Just pre -> pure pre
          Nothing -> encodeAndHashImplSection item.backend.implementations item.exportedDicts
      mbMeta <- buildCachedMeta preloaded.live item enc
      case mbMeta of
        Nothing -> pure false
        Just meta -> do
          metaBytes <- encodeMeta meta
          jsBytes <- encodeJs
            { modularJs: item.modularJs
            , sourceMap: item.sourceMap
            , bundleBlock: item.bundleBlock
            }
          Bin.saveCacheFileIndexed preloaded.index session.directory selfKey item.name metaBytes
            jsBytes
            enc.bytes

encodeAritiesInt :: FnArityMap -> Map String Int
encodeAritiesInt arities = Map.fromFoldable $
  map (\(Tuple (Qualified _ (Ident k)) conv) -> Tuple k (encodeFnConv conv))
    (Map.toUnfoldable arities :: Array _)

buildCachedMeta
  :: Bin.LiveState -> FreshSaveInput -> EncodedImplSection -> Effect (Maybe CachedMeta)
buildCachedMeta live item enc = do
  mbReadImpls <- case item.reads of
    Nothing -> pure (Just [])
    Just reads -> collectReadImpls live reads.implementations
  readDicts <- resolveDictReads live item.dictReadTargets
  pure $ map (\ri -> mkMeta ri readDicts) mbReadImpls
  where
  ctorRecs = ctorsToRecords item.ctors
  readDirs = case item.reads of
    Nothing -> []
    Just reads -> Array.mapMaybe collectDir (Map.toUnfoldable reads.directives :: Array _)
  collectDir (Tuple (Qualified mbMod (Ident ident)) expected) =
    map (\(ModuleName owner) -> { owner, ident, expected }) mbMod
  mkMeta readImpls readDicts =
    { moduleName: item.name
    , hasModular: isJust item.modularJs
    , modularSha: item.modularSha
    , hasSourceMap: isJust item.sourceMap
    , sourceMapSha: item.sourceMapSha
    , hasBundle: isJust item.bundleBlock
    , hasForeign: item.hasForeign
    , foreignSha: item.foreignSha
    , runtimeHelpers: item.runtimeHelpers
    , directives: item.backend.directives
    , ctors: ctorRecs
    , ctorsHash: hashOwnerSummary (hashCtorRecords ctorRecs) item.intSafe
    , arities: encodeAritiesInt item.arities
    , intSafe: item.intSafe
    , dictHashes: enc.dictHashes
    , implHashes: enc.implHashes
    , readImpls
    , readDirectives: readDirs
    , readArities: item.readArities
    , readCtors: item.readCtors
    , readDicts
    }

resolveDictReads :: Bin.LiveState -> Array (Qualified Ident) -> Effect (Array ReadImpl)
resolveDictReads live targets = Array.catMaybes <$> traverse step targets
  where
  step (Qualified mbMod (Ident ident)) = case mbMod of
    Nothing -> pure Nothing
    Just (ModuleName owner) -> do
      h <- Bin.lookupImplHash live (dictOwnerPrefix <> owner) ident
      pure (Just { owner, ident, expectedHash: h })

collectReadImpls
  :: Bin.LiveState
  -> Map (Qualified Ident) Boolean
  -> Effect (Maybe (Array ReadImpl))
collectReadImpls live readsMap =
  go (Map.toUnfoldable readsMap :: Array _) 0 Nil
  where
  go entries i acc = case Array.index entries i of
    Nothing -> pure (Just (Array.reverse (Array.fromFoldable acc)))
    Just (Tuple (Qualified mbMod (Ident ident)) found) -> case mbMod of
      Nothing -> go entries (i + 1) acc
      Just (ModuleName owner) ->
        if not found then
          go entries (i + 1) (Cons { owner, ident, expectedHash: "" } acc)
        else do
          h <- Bin.lookupImplHash live owner ident
          if h == "" then pure Nothing
          else go entries (i + 1) (Cons { owner, ident, expectedHash: h } acc)

-- | Collect all external modules and external qualified vars referenced inside
-- | a `BackendModule`'s bindings (used for DAG dependency awaiting & cache reads).
collectExternalRefs
  :: ModuleName
  -> BackendModule
  -> { mods :: Set ModuleName, vars :: Set (Qualified Ident) }
collectExternalRefs ownMod mod =
  foldl
    ( \acc grp ->
        foldl (\a (Tuple _ expr) -> walkNeutral ownMod a expr) acc grp.bindings
    )
    { mods: Set.empty, vars: Set.empty }
    mod.bindings

-- | Collect external modules referenced inside a `StaticDicts` map.
collectDictExternalMods :: ModuleName -> StaticDicts -> Set ModuleName
collectDictExternalMods ownMod dicts =
  ( foldl
      ( \acc dict ->
          let
            a1 = foldl (\a f -> walkNeutral ownMod a f.value) acc dict.frames
          in
            foldl (\a (Prop _ v) -> walkNeutral ownMod a v) a1 dict.props
      )
      { mods: Set.empty, vars: Set.empty }
      (Array.fromFoldable (Map.values dicts))
  ).mods

-- | Collect external qualified vars referenced inside a single `StaticDict`.
collectSingleDictExternalVars :: ModuleName -> StaticDict -> Set (Qualified Ident)
collectSingleDictExternalVars ownMod dict =
  let
    a1 = foldl (\a f -> walkNeutral ownMod a f.value) { mods: Set.empty, vars: Set.empty }
      dict.frames
  in
    (foldl (\a (Prop _ v) -> walkNeutral ownMod a v) a1 dict.props).vars

walkNeutral
  :: ModuleName
  -> { mods :: Set ModuleName, vars :: Set (Qualified Ident) }
  -> NeutralExpr
  -> { mods :: Set ModuleName, vars :: Set (Qualified Ident) }
walkNeutral ownMod acc (NeutralExpr syn) = case syn of
  Var q@(Qualified (Just mn) _) | mn /= ownMod ->
    { mods: Set.insert mn acc.mods, vars: Set.insert q acc.vars }
  Var _ -> acc
  Local _ _ -> acc
  CtorDef _ _ _ _ -> acc
  PrimUndefined -> acc
  Fail _ -> acc
  Lit lit -> case lit of
    LitArray xs -> foldl (walkNeutral ownMod) acc xs
    LitRecord ps -> foldl (\a (Prop _ v) -> walkNeutral ownMod a v) acc ps
    _ -> acc
  App fn args ->
    foldl (walkNeutral ownMod) (walkNeutral ownMod acc fn) (NEA.toArray args)
  TypeApp fn _ -> walkNeutral ownMod acc fn
  Typed _ e -> walkNeutral ownMod acc e
  Abs _ body -> walkNeutral ownMod acc body
  UncurriedApp fn args -> foldl (walkNeutral ownMod) (walkNeutral ownMod acc fn) args
  UncurriedAbs _ body -> walkNeutral ownMod acc body
  UncurriedEffectApp fn args -> foldl (walkNeutral ownMod) (walkNeutral ownMod acc fn) args
  UncurriedEffectAbs _ body -> walkNeutral ownMod acc body
  Accessor target accessor ->
    let
      acc1 = walkNeutral ownMod acc target
    in
      case accessor of
        GetCtorField (Qualified (Just mn) _) _ _ _ _ _ | mn /= ownMod ->
          acc1 { mods = Set.insert mn acc1.mods }
        _ -> acc1
  Update target ps ->
    foldl (\a (Prop _ v) -> walkNeutral ownMod a v) (walkNeutral ownMod acc target) ps
  CtorSaturated (Qualified (Just mn) _) _ _ _ fs ->
    let
      acc1 = if mn /= ownMod then acc { mods = Set.insert mn acc.mods } else acc
    in
      foldl (\a (Tuple _ v) -> walkNeutral ownMod a v) acc1 fs
  CtorSaturated _ _ _ _ fs ->
    foldl (\a (Tuple _ v) -> walkNeutral ownMod a v) acc fs
  LetRec _ bs body ->
    walkNeutral ownMod (foldl (\a (Tuple _ v) -> walkNeutral ownMod a v) acc (NEA.toArray bs)) body
  Let _ _ v body -> walkNeutral ownMod (walkNeutral ownMod acc v) body
  EffectBind _ _ v body -> walkNeutral ownMod (walkNeutral ownMod acc v) body
  EffectPure e -> walkNeutral ownMod acc e
  EffectDefer e -> walkNeutral ownMod acc e
  Branch ps def ->
    walkNeutral ownMod
      (foldl (\a (Pair c b) -> walkNeutral ownMod (walkNeutral ownMod a c) b) acc (NEA.toArray ps))
      def
  PrimOp op -> case op of
    Op1 (OpIsTag (Qualified (Just mn) _)) a ->
      let
        acc1 = if mn /= ownMod then acc { mods = Set.insert mn acc.mods } else acc
      in
        walkNeutral ownMod acc1 a
    Op1 _ a -> walkNeutral ownMod acc a
    Op2 _ a b -> walkNeutral ownMod (walkNeutral ownMod acc a) b
  PrimEffect eff -> case eff of
    EffectRefNew a -> walkNeutral ownMod acc a
    EffectRefRead a -> walkNeutral ownMod acc a
    EffectRefWrite a b -> walkNeutral ownMod (walkNeutral ownMod acc a) b
