-- | Binary wire encoding, decoding, and summary hashing for cross-module
-- | Int32-safe parameter maps (`Purjs.JsPass.IntArrayOpt`).
module Purjs.Build.CacheWire.IntSafe
  ( IntSafeWire
  , encodeIntSafe
  , decodeIntSafe
  , hashOwnerSummary
  , writeIntSafe
  , readIntSafe
  ) where

import Prelude

import Data.Array as Array
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.String as String
import Data.String.CodeUnits as SCU
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Purjs.Build.CacheBin
  ( BinReader
  , BinWriter
  , readStr
  , readVarInt
  , sha256Utf8
  , writeStr
  , writeVarInt
  )
import Purjs.Build.CacheWire.Primitives (readArray, readMap, writeArray, writeMap)
import Purjs.JsAst (JsIdent(..))
import Purjs.JsPass.IntArrayOpt.Analyze (ExtSafeMap)
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName, Qualified(..))

type IntSafeWire = Map String (Array Int)

encodeJsIdentKey :: JsIdent -> String
encodeJsIdentKey = case _ of
  JsUserIdent (Ident s) -> "u:" <> s
  JsSuffixedIdent (Ident s) suf -> "s:" <> suf <> ":" <> s
  JsGenIdent s -> "g:" <> s

decodeJsIdentKey :: String -> Maybe JsIdent
decodeJsIdentKey key = case SCU.take 2 key of
  "u:" -> Just (JsUserIdent (Ident (SCU.drop 2 key)))
  "g:" -> Just (JsGenIdent (SCU.drop 2 key))
  "s:" ->
    let
      rest = SCU.drop 2 key
    in
      case SCU.indexOf (String.Pattern ":") rest of
        Just ix -> Just (JsSuffixedIdent (Ident (SCU.drop (ix + 1) rest)) (SCU.take ix rest))
        Nothing -> Nothing
  _ -> Nothing

encodeIntSafe :: Map JsIdent (Set Int) -> IntSafeWire
encodeIntSafe m = Map.fromFoldable $
  map (\(Tuple k s) -> Tuple (encodeJsIdentKey k) (Array.sort (Array.fromFoldable s)))
    (Map.toUnfoldable m :: Array _)

decodeIntSafe :: ModuleName -> IntSafeWire -> ExtSafeMap
decodeIntSafe modName m = Map.fromFoldable $
  Array.mapMaybe
    ( \(Tuple k idxs) ->
        map (\id -> Tuple (Qualified (Just modName) id) (Set.fromFoldable idxs))
          (decodeJsIdentKey k)
    )
    (Map.toUnfoldable m :: Array _)

hashOwnerSummary :: String -> IntSafeWire -> String
hashOwnerSummary ctorsHash intSafe
  | Map.isEmpty intSafe = ctorsHash
  | otherwise =
      let
        entries = Array.sortWith (\(Tuple k _) -> k) (Map.toUnfoldable intSafe :: Array _)
        parts = map (\(Tuple k vs) -> k <> "=" <> String.joinWith "," (map show vs)) entries
      in
        sha256Utf8 (ctorsHash <> "|intsafe|" <> String.joinWith ";" parts)

writeIntSafe :: BinWriter -> IntSafeWire -> Effect Unit
writeIntSafe w = writeMap w writeStr (\w' arr -> writeArray w' writeVarInt arr)

readIntSafe :: BinReader -> Effect IntSafeWire
readIntSafe r = readMap r readStr (\r' -> readArray r' readVarInt)
