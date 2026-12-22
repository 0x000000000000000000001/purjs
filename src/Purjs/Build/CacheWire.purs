-- | Sectioned binary wire codecs for purjs modular cache metadata, emitted JS
-- | payloads (modular, source map, bundle block), PBO implementations, and
-- | cross-module static dictionaries with per-binding SHA-256 hashes.
module Purjs.Build.CacheWire
  ( ImplHash
  , CtorRecord
  , ReadImpl
  , ReadDirective
  , ReadArity
  , ReadOwnerHash
  , CachedMeta
  , CachedJs
  , CachedImplSection
  , EncodedImplSection
  , encodeFnConv
  , decodeFnConv
  , ctorsToRecords
  , recordsToCtors
  , hashCtorRecords
  , encodeMeta
  , decodeMeta
  , encodeJs
  , decodeJs
  , encodeAndHashImplSection
  , decodeImplSection
  , emptyHeaderModule
  ) where

import Prelude

import Data.Array as Array
import Data.List (List(..))
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import Data.Set as Set
import Data.String as String
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Purjs.Build.CacheBin
  ( BinBytes
  , BinReader
  , BinWriter
  , beginBindingHash
  , endBindingHash
  , failReader
  , finishWriter
  , newDualWriter
  , newWriter
  , readStr
  , readU8
  , readVarInt
  , sha256Utf8
  , writeStr
  , writeU8
  , writeVarInt
  )
import Purjs.Build.CacheWire.Analysis
  ( readAnalysis
  , readExternImpl
  , writeAnalysis
  , writeExternImpl
  )
import Purjs.Build.CacheWire.ExprType (WireReader, openWireReader, wireReaderAtEnd)
import Purjs.Build.CacheWire.Primitives
  ( readArray
  , readBool
  , readMap
  , readMaybe
  , readQualIdent
  , writeArray
  , writeBool
  , writeMap
  , writeMaybe
  , writeQualIdent
  )
import Purjs.Build.CacheWire.Syntax (readNeutralExpr, writeNeutralExpr)
import Purjs.Build.CacheWire.SyntaxOps (readBinder, readPropExpr, writeBinder, writePropExpr)
import Purjs.CodeGen.Convert (CtorMetaMap, FnConv(..))
import Purjs.Printer (BundleBlock)
import Purjs.TastPass.StaticSpec.Support (StaticDict, StaticDicts)
import PureScript.Backend.Optimizer.Convert (BackendImplementations, BackendModule)
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))
import PureScript.Backend.Optimizer.Semantics
  ( EvalRef(..)
  , InlineAccessor(..)
  , InlineDirective(..)
  , InlineDirectiveMap
  )
import PureScript.Backend.Optimizer.Syntax (Level(..))

type ImplHash = { ident :: String, hash :: String }
type CtorRecord = { ident :: String, size :: Int, tag :: Int, nullarySingleton :: String }
type ReadImpl = { owner :: String, ident :: String, expectedHash :: String }

type ReadDirective =
  { owner :: String
  , ident :: String
  , expected :: Maybe (Map InlineAccessor InlineDirective)
  }

type ReadArity = { owner :: String, key :: String, expected :: Maybe Int }
type ReadOwnerHash = { owner :: String, expectedHash :: String }

type CachedMeta =
  { moduleName :: String
  , hasModular :: Boolean
  , modularSha :: String
  , hasSourceMap :: Boolean
  , sourceMapSha :: String
  , hasBundle :: Boolean
  , hasForeign :: Boolean
  , foreignSha :: String
  , runtimeHelpers :: Array String
  , directives :: InlineDirectiveMap
  , ctors :: Array CtorRecord
  , ctorsHash :: String
  , arities :: Map String Int
  , dictHashes :: Array ImplHash
  , implHashes :: Array ImplHash
  , readImpls :: Array ReadImpl
  , readDirectives :: Array ReadDirective
  , readArities :: Array ReadArity
  , readCtors :: Array ReadOwnerHash
  , readDicts :: Array ReadImpl
  }

type CachedJs =
  { modularJs :: Maybe String
  , sourceMap :: Maybe String
  , bundleBlock :: Maybe BundleBlock
  }

type CachedImplSection =
  { implementations :: BackendImplementations
  , exportedDicts :: StaticDicts
  }

type EncodedImplSection =
  { bytes :: BinBytes
  , implHashes :: Array ImplHash
  , dictHashes :: Array ImplHash
  }

encodeFnConv :: FnConv -> Int
encodeFnConv = case _ of
  FnPureUncurried n -> n
  FnEffectDirect n -> negate (n + 1)

decodeFnConv :: Int -> FnConv
decodeFnConv n
  | n < 0 = FnEffectDirect (negate n - 1)
  | otherwise = FnPureUncurried n

ctorsToRecords :: CtorMetaMap -> Array CtorRecord
ctorsToRecords ctors =
  map
    ( \(Tuple (Qualified _ (Ident ident)) info) ->
        { ident
        , size: info.size
        , tag: info.tag
        , nullarySingleton: maybe "" (\(Ident s) -> s) info.nullarySingleton
        }
    )
    (Map.toUnfoldable ctors :: Array _)

recordsToCtors :: ModuleName -> Array CtorRecord -> CtorMetaMap
recordsToCtors mn recs =
  Map.fromFoldable $ map
    ( \r -> Tuple (Qualified (Just mn) (Ident r.ident))
        { size: r.size
        , tag: r.tag
        , nullarySingleton:
            if r.nullarySingleton == "" then Nothing else Just (Ident r.nullarySingleton)
        }
    )
    recs

hashCtorRecords :: Array CtorRecord -> String
hashCtorRecords recs =
  sha256Utf8 $ String.joinWith "\n" $
    map (\r -> r.ident <> ":" <> show r.size <> ":" <> show r.tag <> ":" <> r.nullarySingleton) recs

emptyHeaderModule :: ModuleName -> InlineDirectiveMap -> BackendModule
emptyHeaderModule name directives =
  { name
  , comments: []
  , imports: Set.empty
  , dataTypes: Map.empty
  , bindings: []
  , exports: Set.empty
  , reExports: Set.empty
  , dataDecls: []
  , classDecls: []
  , foreign: Map.empty
  , implementations: Map.empty
  , directives
  }

writeEvalRef :: BinWriter -> EvalRef -> Effect Unit
writeEvalRef w = case _ of
  EvalExtern qi -> do
    writeU8 w 0
    writeQualIdent w qi
  EvalLocal mbId (Level lvl) -> do
    writeU8 w 1
    writeMaybe w (\w' (Ident s) -> writeStr w' s) mbId
    writeVarInt w lvl

readEvalRef :: BinReader -> Effect EvalRef
readEvalRef r = readU8 r >>= case _ of
  0 -> EvalExtern <$> readQualIdent r
  1 -> do
    mbId <- readMaybe r (\r' -> Ident <$> readStr r')
    lvl <- readVarInt r
    pure (EvalLocal mbId (Level lvl))
  _ -> do
    failReader r
    pure (EvalLocal Nothing (Level 0))

writeInlineAccessor :: BinWriter -> InlineAccessor -> Effect Unit
writeInlineAccessor w = case _ of
  InlineProp s -> do
    writeU8 w 0
    writeStr w s
  InlineSpineProp s -> do
    writeU8 w 1
    writeStr w s
  InlineRef -> writeU8 w 2

readInlineAccessor :: BinReader -> Effect InlineAccessor
readInlineAccessor r = readU8 r >>= case _ of
  0 -> InlineProp <$> readStr r
  1 -> InlineSpineProp <$> readStr r
  2 -> pure InlineRef
  _ -> do
    failReader r
    pure InlineRef

writeInlineDirective :: BinWriter -> InlineDirective -> Effect Unit
writeInlineDirective w = case _ of
  InlineDefault -> writeU8 w 0
  InlineNever -> writeU8 w 1
  InlineAlways -> writeU8 w 2
  InlineArity n -> do
    writeU8 w 3
    writeVarInt w n

readInlineDirective :: BinReader -> Effect InlineDirective
readInlineDirective r = readU8 r >>= case _ of
  0 -> pure InlineDefault
  1 -> pure InlineNever
  2 -> pure InlineAlways
  3 -> InlineArity <$> readVarInt r
  _ -> do
    failReader r
    pure InlineDefault

writeDirEntries :: BinWriter -> Map InlineAccessor InlineDirective -> Effect Unit
writeDirEntries w = writeMap w writeInlineAccessor writeInlineDirective

readDirEntries :: BinReader -> Effect (Map InlineAccessor InlineDirective)
readDirEntries r = readMap r readInlineAccessor readInlineDirective

writeStaticDict :: BinWriter -> StaticDict -> Effect Unit
writeStaticDict w dict = do
  writeArray w
    ( \w' f -> do
        writeBinder w' (Tuple f.ident f.level)
        writeNeutralExpr w' f.value
    )
    dict.frames
  writeArray w (writePropExpr writeNeutralExpr) dict.props

readStaticDict :: WireReader -> Effect StaticDict
readStaticDict wr = do
  frames <- readArray wr.r \r' -> do
    Tuple ident level <- readBinder r'
    value <- readNeutralExpr wr
    pure { ident, level, value }
  props <- readArray wr.r (\_ -> readPropExpr readNeutralExpr wr)
  pure { frames, props }

runDecode :: forall a. BinBytes -> (WireReader -> Effect a) -> Effect (Maybe a)
runDecode bytes decode = openWireReader bytes >>= case _ of
  Nothing -> pure Nothing
  Just wr -> do
    val <- decode wr
    atEnd <- wireReaderAtEnd wr
    pure (if atEnd then Just val else Nothing)

-- | Encode a module's PBO implementations and exported static dictionaries,
-- | computing independent per-binding SHA-256 hashes in one traversal.
encodeAndHashImplSection
  :: BackendImplementations -> StaticDicts -> Effect EncodedImplSection
encodeAndHashImplSection impls dicts = do
  w <- newDualWriter
  let implEntries = Map.toUnfoldable impls :: Array _
  writeVarInt w (Array.length implEntries)
  implHashes <- goImpls w implEntries 0 Nil
  let dictEntries = Map.toUnfoldable dicts :: Array _
  writeVarInt w (Array.length dictEntries)
  dictHashes <- goDicts w dictEntries 0 Nil
  bytes <- finishWriter w
  pure { bytes, implHashes, dictHashes }
  where
  goImpls w entries i acc = case Array.index entries i of
    Nothing -> pure (Array.reverse (Array.fromFoldable acc))
    Just (Tuple qi@(Qualified _ (Ident ident)) (Tuple an ex)) -> do
      writeQualIdent w qi
      beginBindingHash w
      writeAnalysis w an
      writeExternImpl w ex
      hash <- endBindingHash w
      goImpls w entries (i + 1) (Cons { ident, hash } acc)

  goDicts w entries i acc = case Array.index entries i of
    Nothing -> pure (Array.reverse (Array.fromFoldable acc))
    Just (Tuple qi@(Qualified _ (Ident ident)) dict) -> do
      writeQualIdent w qi
      beginBindingHash w
      writeStaticDict w dict
      hash <- endBindingHash w
      goDicts w entries (i + 1) (Cons { ident, hash } acc)

decodeImplSection :: BinBytes -> Effect (Maybe CachedImplSection)
decodeImplSection bytes = runDecode bytes \wr -> do
  implementations <- readMap wr.r readQualIdent \r' -> do
    an <- readAnalysis r'
    ex <- readExternImpl wr
    pure (Tuple an ex)
  exportedDicts <- readMap wr.r readQualIdent (\_ -> readStaticDict wr)
  pure { implementations, exportedDicts }

writeBundleBlock :: BinWriter -> BundleBlock -> Effect Unit
writeBundleBlock w b = do
  let ModuleName mn = b.name
  writeStr w mn
  writeArray w (\w' (ModuleName m) -> writeStr w' m) b.imports
  writeArray w writeStr (Set.toUnfoldable b.runtimeHelpers :: Array String)
  writeArray w writeStr b.foreignRefs
  writeArray w writeStr b.hoistedImports
  writeStr w b.code

readBundleBlock :: BinReader -> Effect BundleBlock
readBundleBlock r = do
  name <- ModuleName <$> readStr r
  imports <- readArray r (\r' -> ModuleName <$> readStr r')
  runtimeHelpers <- Set.fromFoldable <$> readArray r readStr
  foreignRefs <- readArray r readStr
  hoistedImports <- readArray r readStr
  code <- readStr r
  pure { name, imports, runtimeHelpers, foreignRefs, hoistedImports, code }

encodeJs :: CachedJs -> Effect BinBytes
encodeJs js = do
  w <- newWriter
  writeMaybe w writeStr js.modularJs
  writeMaybe w writeStr js.sourceMap
  writeMaybe w writeBundleBlock js.bundleBlock
  finishWriter w

decodeJs :: BinBytes -> Effect (Maybe CachedJs)
decodeJs bytes = runDecode bytes \wr -> do
  modularJs <- readMaybe wr.r readStr
  sourceMap <- readMaybe wr.r readStr
  bundleBlock <- readMaybe wr.r readBundleBlock
  pure { modularJs, sourceMap, bundleBlock }

encodeMeta :: CachedMeta -> Effect BinBytes
encodeMeta meta = do
  w <- newWriter
  writeStr w meta.moduleName
  writeBool w meta.hasModular
  writeStr w meta.modularSha
  writeBool w meta.hasSourceMap
  writeStr w meta.sourceMapSha
  writeBool w meta.hasBundle
  writeBool w meta.hasForeign
  writeStr w meta.foreignSha
  writeArray w writeStr meta.runtimeHelpers
  writeMap w writeEvalRef writeDirEntries meta.directives
  writeArray w
    ( \w' c -> do
        writeStr w' c.ident
        writeVarInt w' c.size
        writeVarInt w' c.tag
        writeStr w' c.nullarySingleton
    )
    meta.ctors
  writeStr w meta.ctorsHash
  writeMap w writeStr writeVarInt meta.arities
  writeArray w writeImplHash meta.dictHashes
  writeArray w writeImplHash meta.implHashes
  writeArray w writeReadImpl meta.readImpls
  writeArray w
    ( \w' rd -> do
        writeStr w' rd.owner
        writeStr w' rd.ident
        writeMaybe w' writeDirEntries rd.expected
    )
    meta.readDirectives
  writeArray w
    ( \w' ra -> do
        writeStr w' ra.owner
        writeStr w' ra.key
        writeMaybe w' writeVarInt ra.expected
    )
    meta.readArities
  writeArray w
    ( \w' rc -> do
        writeStr w' rc.owner
        writeStr w' rc.expectedHash
    )
    meta.readCtors
  writeArray w writeReadImpl meta.readDicts
  finishWriter w
  where
  writeImplHash w' h = do
    writeStr w' h.ident
    writeStr w' h.hash
  writeReadImpl w' ri = do
    writeStr w' ri.owner
    writeStr w' ri.ident
    writeStr w' ri.expectedHash

decodeMeta :: BinBytes -> Effect (Maybe CachedMeta)
decodeMeta bytes = runDecode bytes \wr -> do
  let r = wr.r
  moduleName <- readStr r
  hasModular <- readBool r
  modularSha <- readStr r
  hasSourceMap <- readBool r
  sourceMapSha <- readStr r
  hasBundle <- readBool r
  hasForeign <- readBool r
  foreignSha <- readStr r
  runtimeHelpers <- readArray r readStr
  directives <- readMap r readEvalRef readDirEntries
  ctors <- readArray r \r' -> do
    ident <- readStr r'
    size <- readVarInt r'
    tag <- readVarInt r'
    nullarySingleton <- readStr r'
    pure { ident, size, tag, nullarySingleton }
  ctorsHash <- readStr r
  arities <- readMap r readStr readVarInt
  dictHashes <- readArray r readImplHash
  implHashes <- readArray r readImplHash
  readImpls <- readArray r readReadImpl
  readDirectives <- readArray r \r' -> do
    owner <- readStr r'
    ident <- readStr r'
    expected <- readMaybe r' readDirEntries
    pure { owner, ident, expected }
  readArities <- readArray r \r' -> do
    owner <- readStr r'
    key <- readStr r'
    expected <- readMaybe r' readVarInt
    pure { owner, key, expected }
  readCtors <- readArray r \r' -> do
    owner <- readStr r'
    expectedHash <- readStr r'
    pure { owner, expectedHash }
  readDicts <- readArray r readReadImpl
  pure
    { moduleName
    , hasModular
    , modularSha
    , hasSourceMap
    , sourceMapSha
    , hasBundle
    , hasForeign
    , foreignSha
    , runtimeHelpers
    , directives
    , ctors
    , ctorsHash
    , arities
    , dictHashes
    , implHashes
    , readImpls
    , readDirectives
    , readArities
    , readCtors
    , readDicts
    }
  where
  readImplHash r' = do
    ident <- readStr r'
    hash <- readStr r'
    pure { ident, hash }
  readReadImpl r' = do
    owner <- readStr r'
    ident <- readStr r'
    expectedHash <- readStr r'
    pure { owner, ident, expectedHash }
