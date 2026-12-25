-- | Pure Base64-VLQ Source Map v3 (ECMA-426) encoder for generated ES modules.
-- | Zero FFI dependencies: identical output on JS and native Rust hosts.
module Purjs.SourceMap
  ( SourcePos0
  , SourceMapping
  , BindingSpans
  , encodeVlq
  , buildSourceMapJson
  , extractBindingSpans
  , extractMuBindingSpans
  , relativeSourcePath
  ) where

import Prelude

import Data.Array as Array
import Data.Foldable (foldl)
import Data.Int.Bits ((.&.), (.|.), shl, zshr)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.String as String
import Data.String.CodeUnits as SCU
import Data.String.Pattern (Pattern(..))
import Mu.CoreFn.Types as Mu
import Purjs.JsAst.Names (escapeString)
import PureScript.Backend.Optimizer.CoreFn
  ( Ann(..)
  , Bind(..)
  , Binding(..)
  , Ident(..)
  , Module(..)
  )

type SourcePos0 =
  { line :: Int
  , column :: Int
  }

type SourceMapping =
  { genLine :: Int
  , genCol :: Int
  , origLine :: Int
  , origCol :: Int
  , name :: Maybe String
  }

type BindingSpans = Map Ident SourcePos0

vlqAlphabet :: Array Char
vlqAlphabet = SCU.toCharArray "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

vlqChar :: Int -> Char
vlqChar i = fromMaybe 'A' (Array.index vlqAlphabet i)

-- | Encode a signed integer into ECMA-426 Base64-VLQ.
encodeVlq :: Int -> String
encodeVlq n =
  let
    unsigned =
      if n < 0 then ((negate n) `shl` 1) .|. 1
      else n `shl` 1
  in
    SCU.fromCharArray (go unsigned [])
  where
  go v acc =
    let
      digit0 = v .&. 31
      rest = v `zshr` 5
      digit = if rest > 0 then digit0 .|. 32 else digit0
      acc' = Array.snoc acc (vlqChar digit)
    in
      if rest > 0 then go rest acc' else acc'

-- | Extract 0-indexed declaration start positions from a `CoreFn.Module`.
extractBindingSpans :: Module Ann -> BindingSpans
extractBindingSpans (Module m) = foldl addBind Map.empty m.decls
  where
  addBind acc = case _ of
    NonRec b -> addOne acc b
    Rec bs -> foldl addOne acc bs

  addOne acc (Binding (Ann ann) ident _) =
    if ann.span.start.line > 0 then
      Map.insert ident
        { line: max 0 (ann.span.start.line - 1)
        , column: max 0 (ann.span.start.column - 1)
        }
        acc
    else
      acc

-- | Extract 0-indexed declaration start positions directly from a `Mu.Module`.
extractMuBindingSpans :: Mu.Module -> BindingSpans
extractMuBindingSpans mod = foldl addBind Map.empty mod.decls
  where
  addBind acc = case _ of
    Mu.NonRec ann ident _ -> addOne acc ann ident
    Mu.Rec bs -> foldl (\a b -> addOne a b.ann b.ident) acc bs

  addOne acc ann ident =
    if ann.sourceSpan.start.line > 0 then
      Map.insert (Ident ident)
        { line: max 0 (ann.sourceSpan.start.line - 1)
        , column: max 0 (ann.sourceSpan.start.column - 1)
        }
        acc
    else
      acc

-- | Compute a relative path from `outputDir/modName` to `sourcePath` so
-- | `node --enable-source-maps` and browsers locate the original `.purs` file.
relativeSourcePath :: String -> String -> String -> String
relativeSourcePath outputDir modName sourcePath
  | SCU.take 1 sourcePath == "/" = sourcePath
  | otherwise =
      let
        fromSegs = splitClean (outputDir <> "/" <> modName)
        toSegs = splitClean sourcePath
        common = countCommon fromSegs toSegs
        ups = Array.replicate (Array.length fromSegs - common) ".."
        rest = Array.drop common toSegs
      in
        String.joinWith "/" (ups <> rest)
      where
      splitClean p =
        Array.filter (\s -> s /= "" && s /= ".")
          (String.split (Pattern "/") (String.replaceAll (Pattern "\\") (String.Replacement "/") p))

      countCommon a b = go 0
        where
        go i = case Array.index a i, Array.index b i of
          Just x, Just y | x == y -> go (i + 1)
          _, _ -> i

-- | Build a Source Map v3 JSON string from generated line mappings.
-- | `mappings` must be sorted by `(genLine, genCol)`.
buildSourceMapJson :: String -> String -> Int -> Array SourceMapping -> String
buildSourceMapJson fileName sourceFile totalLines mappings =
  let
    nameTable = foldl collectName { list: [], idx: Map.empty } mappings
    encoded = encodeMappings nameTable.idx totalLines mappings
    namesJson = "[" <> String.joinWith "," (map escapeString nameTable.list) <> "]"
  in
    "{\"version\":3,\"file\":" <> escapeString fileName
      <> ",\"sources\":["
      <> escapeString sourceFile
      <> "],\"names\":"
      <> namesJson
      <> ",\"mappings\":"
      <> escapeString encoded
      <> "}\n"
  where
  collectName acc m = case m.name of
    Nothing -> acc
    Just nm ->
      if Map.member nm acc.idx then acc
      else
        { list: Array.snoc acc.list nm
        , idx: Map.insert nm (Array.length acc.list) acc.idx
        }

encodeMappings :: Map String Int -> Int -> Array SourceMapping -> String
encodeMappings nameIdx totalLines mappings =
  let
    initSt =
      { curLine: 0
      , prevGenCol: 0
      , prevSrc: 0
      , prevOrigLine: 0
      , prevOrigCol: 0
      , prevName: 0
      , firstOnLine: true
      , parts: []
      }
    finalSt = foldl step initSt mappings
    trailing =
      if totalLines > finalSt.curLine + 1 then
        Array.replicate (totalLines - finalSt.curLine - 1) ";"
      else
        []
  in
    String.joinWith "" (finalSt.parts <> trailing)
  where
  step st m =
    let
      st1 =
        if m.genLine > st.curLine then
          let
            semis = String.joinWith "" (Array.replicate (m.genLine - st.curLine) ";")
          in
            st
              { curLine = m.genLine
              , prevGenCol = 0
              , firstOnLine = true
              , parts = Array.snoc st.parts semis
              }
        else
          st
      sep = if st1.firstOnLine then "" else ","
      baseSeg =
        encodeVlq (m.genCol - st1.prevGenCol)
          <> encodeVlq (0 - st1.prevSrc)
          <> encodeVlq (m.origLine - st1.prevOrigLine)
          <> encodeVlq (m.origCol - st1.prevOrigCol)
      nameSegAndNext = case m.name >>= flip Map.lookup nameIdx of
        Just nIdx ->
          { seg: baseSeg <> encodeVlq (nIdx - st1.prevName), nextName: nIdx }
        Nothing ->
          { seg: baseSeg, nextName: st1.prevName }
    in
      st1
        { prevGenCol = m.genCol
        , prevSrc = 0
        , prevOrigLine = m.origLine
        , prevOrigCol = m.origCol
        , prevName = nameSegAndNext.nextName
        , firstOnLine = false
        , parts = Array.snoc st1.parts (sep <> nameSegAndNext.seg)
        }
