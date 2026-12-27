-- | Binary wire codec for tree-shakeable `BundleBlock` records in `CacheWire`.
module Purjs.Build.CacheWire.Bundle
  ( writeBundleBlock
  , readBundleBlock
  ) where

import Prelude

import Data.Set as Set
import Effect (Effect)
import Purjs.Build.CacheBin (BinReader, BinWriter, readStr, writeStr)
import Purjs.Build.CacheWire.Primitives (readArray, readBool, writeArray, writeBool)
import Purjs.Printer (BundleBlock)
import PureScript.Backend.Optimizer.CoreFn (ModuleName(..))

writeBundleBlock :: BinWriter -> BundleBlock -> Effect Unit
writeBundleBlock w b = do
  let ModuleName mn = b.name
  writeStr w mn
  writeArray w (\w' (ModuleName m) -> writeStr w' m) b.imports
  writeArray w writeStr (Set.toUnfoldable b.runtimeHelpers :: Array String)
  writeArray w writeStr b.foreignRefs
  writeArray w writeStr b.hoistedImports
  writeStr w b.foreignCode
  writeArray w writeBundleStmt b.stmts
  writeArray w writeStr b.localExports
  writeArray w (\w' fe -> writeStr w' fe.exported *> writeStr w' fe.entry) b.foreignExports
  writeArray w
    (\w' re -> writeStr w' re.exported *> writeStr w' re.targetMod *> writeStr w' re.targetIdent)
    b.reExports
  where
  writeBundleStmt w' st = do
    writeArray w' writeStr st.idents
    writeBool w' st.isPure
    writeArray w' writeStr st.localRefs
    writeArray w' (\w'' r -> writeStr w'' r.mod *> writeStr w'' r.ident) st.modRefs
    writeBool w' st.usesForeign
    writeArray w' writeStr st.runtimeHelpers
    writeStr w' st.code

readBundleBlock :: BinReader -> Effect BundleBlock
readBundleBlock r = do
  name <- ModuleName <$> readStr r
  imports <- readArray r (\r' -> ModuleName <$> readStr r')
  runtimeHelpers <- Set.fromFoldable <$> readArray r readStr
  foreignRefs <- readArray r readStr
  hoistedImports <- readArray r readStr
  foreignCode <- readStr r
  stmts <- readArray r readBundleStmt
  localExports <- readArray r readStr
  foreignExports <- readArray r \r' -> do
    exported <- readStr r'
    entry <- readStr r'
    pure { exported, entry }
  reExports <- readArray r \r' -> do
    exported <- readStr r'
    targetMod <- readStr r'
    targetIdent <- readStr r'
    pure { exported, targetMod, targetIdent }
  pure
    { name
    , imports
    , runtimeHelpers
    , foreignRefs
    , hoistedImports
    , foreignCode
    , stmts
    , localExports
    , foreignExports
    , reExports
    }
  where
  readBundleStmt r' = do
    idents <- readArray r' readStr
    isPure <- readBool r'
    localRefs <- readArray r' readStr
    modRefs <- readArray r' \r'' -> do
      mod <- readStr r''
      ident <- readStr r''
      pure { mod, ident }
    usesForeign <- readBool r'
    runtimeHelpers <- readArray r' readStr
    code <- readStr r'
    pure { idents, isPure, localRefs, modRefs, usesForeign, runtimeHelpers, code }
