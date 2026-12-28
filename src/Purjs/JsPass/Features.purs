-- | Zero-allocation bitmask AST feature scan for `Purjs.JsPass.Pipeline` to skip
-- | guaranteed no-op optimization passes without cloning the AST or allocating records.
module Purjs.JsPass.Features
  ( AstFeatures
  , bitWhile
  , bitDataOrd
  , bitEitherCtor
  , bitReplicate
  , bitJoinEmpty
  , bitBranch
  , bitField1
  , bitLocalConst
  , bitLocalArrow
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
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))

type AstFeatures =
  { hasWhile :: Boolean
  , hasDataOrd :: Boolean
  , hasEitherCtor :: Boolean
  , hasReplicate :: Boolean
  , hasJoinEmpty :: Boolean
  , hasBranch :: Boolean
  , hasField1 :: Boolean
  , hasLocalConst :: Boolean
  , hasLocalArrow :: Boolean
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

bitReplicate :: Int
bitReplicate = 4096

bitJoinEmpty :: Int
bitJoinEmpty = 8192

bitLocalArrow :: Int
bitLocalArrow = 16384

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
    , hasReplicate: hasFlag m bitReplicate
    , hasJoinEmpty: hasFlag m bitJoinEmpty
    , hasBranch: hasFlag m bitBranch
    , hasField1: hasFlag m bitField1
    , hasLocalConst: hasFlag m bitLocalConst
    , hasLocalArrow: hasFlag m bitLocalArrow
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
      foldl
        ( \a (Tuple _ e) ->
            let
              a1 = case e of
                JsArrow _ _ | not isTop -> a .|. bitLocalArrow
                _ -> a
            in
              scanExpr a1 e
        )
        acc1
        (NEA.toArray bs)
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
  JsSwitch scrut cases def ->
    let
      a1 = scanExpr (acc .|. bitBranch) scrut
      a2 = foldl (\a (Tuple k b) -> scanBlock (scanExpr a k) b) a1 cases
    in
      scanBlock a2 def
  JsBreakLabel _ -> acc

scanExpr :: Int -> JsExpr -> Int
scanExpr acc = case _ of
  JsVar q -> scanVar acc q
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
        JsProp _ "join" | [ JsArrayVal (JsString "") ] <- args -> acc .|. bitJoinEmpty
        _ -> acc
    in
      foldl scanArrElem (scanExpr acc1 fn) args
  JsNew fn args -> foldl scanArrElem (scanExpr acc fn) args
  JsRuntimeCall _ args -> foldl scanExpr acc args
  JsIntrinsic _ args -> foldl scanExpr acc args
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

scanVar :: Int -> Qualified JsIdent -> Int
scanVar a = case _ of
  Qualified (Just (ModuleName "Data.Ord")) _ -> a .|. bitDataOrd
  Qualified (Just (ModuleName "Data.Ordering")) _ -> a .|. bitDataOrd
  Qualified (Just (ModuleName "Data.Either")) _ -> a .|. bitEitherCtor
  Qualified (Just (ModuleName "Data.Array")) (JsUserIdent (Ident "replicateImpl")) ->
    a .|. bitReplicate
  _ -> a

scanArrElem :: Int -> JsArrayElem -> Int
scanArrElem a = case _ of
  JsArrayVal e -> scanExpr a e
  JsArraySpread e -> scanExpr a e

scanObjElem :: Int -> JsObjElem -> Int
scanObjElem a = case _ of
  JsObjSpread e -> scanExpr (a .|. bitObjSpread) e
  JsObjProp k e ->
    let
      a1 = if k == "_1" then a .|. bitField1 else a
    in
      scanExpr a1 e
