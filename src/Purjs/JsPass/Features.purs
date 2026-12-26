-- | Zero-allocation bitmask AST feature scan for `Purjs.JsPass.Pipeline` to skip
-- | guaranteed no-op optimization passes without cloning the AST or allocating records.
module Purjs.JsPass.Features
  ( AstFeatures
  , bitWhile
  , bitDataOrd
  , bitEitherCtor
  , bitBranch
  , bitField1
  , bitLocalConst
  , bitBlockStmt
  , bitObject
  , bitObjSpread
  , bitCtorCall
  , bitArrowCall
  , bitBinary
  , hasFlag
  , scanFeatures
  , scanStmtFlags
  , scanStmtsFlags
  ) where

import Prelude

import Data.Array.NonEmpty as NEA
import Data.Foldable (foldl)
import Data.Int.Bits ((.&.), (.|.))
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsObjElem(..)
  , JsStmt(..)
  )
import Purjs.JsAst.Names (isCtorHelperName)
import PureScript.Backend.Optimizer.CoreFn (ModuleName(..), Qualified(..))

type AstFeatures =
  { hasWhile :: Boolean
  , hasDataOrd :: Boolean
  , hasEitherCtor :: Boolean
  , hasBranch :: Boolean
  , hasField1 :: Boolean
  , hasLocalConst :: Boolean
  , hasBlockStmt :: Boolean
  , hasObject :: Boolean
  , hasObjSpread :: Boolean
  , hasCtorCall :: Boolean
  , hasArrowCall :: Boolean
  , hasBinary :: Boolean
  }

bitWhile :: Int
bitWhile = 1

bitDataOrd :: Int
bitDataOrd = 2

bitEitherCtor :: Int
bitEitherCtor = 4

bitBranch :: Int
bitBranch = 8

bitField1 :: Int
bitField1 = 16

bitLocalConst :: Int
bitLocalConst = 32

bitBlockStmt :: Int
bitBlockStmt = 64

bitObject :: Int
bitObject = 128

bitObjSpread :: Int
bitObjSpread = 256

bitCtorCall :: Int
bitCtorCall = 512

bitArrowCall :: Int
bitArrowCall = 1024

bitBinary :: Int
bitBinary = 2048

hasFlag :: Int -> Int -> Boolean
hasFlag mask bit = (mask .&. bit) /= 0

scanFeatures :: Array JsStmt -> AstFeatures
scanFeatures stmts =
  let
    m = scanStmtsFlags stmts
  in
    { hasWhile: hasFlag m bitWhile
    , hasDataOrd: hasFlag m bitDataOrd
    , hasEitherCtor: hasFlag m bitEitherCtor
    , hasBranch: hasFlag m bitBranch
    , hasField1: hasFlag m bitField1
    , hasLocalConst: hasFlag m bitLocalConst
    , hasBlockStmt: hasFlag m bitBlockStmt
    , hasObject: hasFlag m bitObject
    , hasObjSpread: hasFlag m bitObjSpread
    , hasCtorCall: hasFlag m bitCtorCall
    , hasArrowCall: hasFlag m bitArrowCall
    , hasBinary: hasFlag m bitBinary
    }

scanStmtsFlags :: Array JsStmt -> Int
scanStmtsFlags stmts = foldl (scanStmt true) 0 stmts

scanStmtFlags :: JsStmt -> Int
scanStmtFlags stmt = scanStmt true 0 stmt

scanBlock :: Int -> Array JsStmt -> Int
scanBlock acc stmts = foldl (scanStmt false) acc stmts

scanStmt :: Boolean -> Int -> JsStmt -> Int
scanStmt isTop acc = case _ of
  JsConst bs ->
    let
      acc1 = if isTop then acc else acc .|. bitLocalConst .|. bitBlockStmt
    in
      foldl (\a (Tuple _ e) -> scanExpr a e) acc1 (NEA.toArray bs)
  JsLet bs ->
    foldl
      ( \a (Tuple _ mb) -> case mb of
          Just e -> scanExpr a e
          Nothing -> a
      )
      acc
      (NEA.toArray bs)
  JsExprStmt e ->
    let
      acc1 = if isTop then acc else acc .|. bitBlockStmt
    in
      scanExpr acc1 e
  JsReturn (Just e) -> scanExpr acc e
  JsReturn Nothing -> acc
  JsIf c t e ->
    scanBlock (scanBlock (scanExpr (acc .|. bitBranch) c) t) e
  JsWhile c b ->
    scanBlock (scanExpr (acc .|. bitWhile) c) b
  JsFor r ->
    let
      a1 = scanExpr acc r.initExpr
      a2 = case r.endIdent of
        Just (Tuple _ e) -> scanExpr a1 e
        Nothing -> a1
    in
      scanBlock (scanExpr (scanExpr a2 r.cond) r.step) r.body
  JsForIn r ->
    scanBlock (scanExpr acc r.objExpr) r.body
  JsBreak -> acc
  JsContinue -> acc
  JsLabeled _ b -> scanBlock acc b
  JsBreakLabel _ -> acc

scanExpr :: Int -> JsExpr -> Int
scanExpr acc = case _ of
  JsVar (Qualified (Just (ModuleName "Data.Ord")) _) -> acc .|. bitDataOrd
  JsVar (Qualified (Just (ModuleName "Data.Either")) _) -> acc .|. bitEitherCtor
  JsVar _ -> acc
  JsForeignVar _ -> acc
  JsRuntimeRef _ -> acc
  JsGlobal _ -> acc
  JsInt _ -> acc
  JsNumber _ -> acc
  JsString _ -> acc
  JsBool _ -> acc
  JsUndefined -> acc
  JsNull -> acc
  JsArray es -> foldl scanArrElem acc es
  JsObject es -> foldl scanObjElem (acc .|. bitObject) es
  JsArrow _ body -> scanBlock acc body
  JsCall fn args ->
    let
      acc1 = case fn of
        JsArrow _ _ -> acc .|. bitArrowCall
        JsVar (Qualified _ (JsGenIdent n)) | isCtorHelperName n -> acc .|. bitCtorCall
        _ -> acc
    in
      foldl scanArrElem (scanExpr acc1 fn) args
  JsNew fn args -> foldl scanArrElem (scanExpr acc fn) args
  JsRuntimeCall _ args -> foldl scanExpr acc args
  JsProp obj field ->
    let
      acc1 = if field == "_1" then acc .|. bitField1 else acc
    in
      scanExpr acc1 obj
  JsIndex obj idx -> scanExpr (scanExpr acc obj) idx
  JsUnary _ e -> scanExpr acc e
  JsBinary _ a b -> scanExpr (scanExpr (acc .|. bitBinary) a) b
  JsTernary c t f -> scanExpr (scanExpr (scanExpr (acc .|. bitBranch) c) t) f
  JsAssign a b -> scanExpr (scanExpr acc a) b
  JsSeq es -> foldl scanExpr acc es
  JsPure e -> scanExpr acc e
  JsComment label e ->
    let
      acc1 =
        if label == "Left" || label == "Right" then acc .|. bitEitherCtor
        else acc
    in
      scanExpr acc1 e
  where
  scanArrElem a = case _ of
    JsArrayVal e -> scanExpr a e
    JsArraySpread e -> scanExpr a e

  scanObjElem a = case _ of
    JsObjSpread e -> scanExpr (a .|. bitObjSpread) e
    JsObjProp k e ->
      let
        a1 = if k == "_1" then a .|. bitField1 else a
      in
        scanExpr a1 e
