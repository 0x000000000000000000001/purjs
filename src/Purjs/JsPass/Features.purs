-- | Single read-only AST feature scan for `Purjs.JsPass.Pipeline` to skip
-- | guaranteed no-op optimization passes without cloning the AST.
module Purjs.JsPass.Features
  ( AstFeatures
  , scanFeatures
  ) where

import Prelude

import Data.Array.NonEmpty as NEA
import Data.Foldable (foldl)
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

emptyFeatures :: AstFeatures
emptyFeatures =
  { hasWhile: false
  , hasDataOrd: false
  , hasEitherCtor: false
  , hasReplicate: false
  , hasJoinEmpty: false
  , hasBranch: false
  , hasField1: false
  , hasLocalConst: false
  , hasLocalArrow: false
  , hasBlockStmt: false
  , hasObject: false
  , hasObjSpread: false
  , hasCtorCall: false
  , hasArrowCall: false
  , hasBinary: false
  }

scanFeatures :: Array JsStmt -> AstFeatures
scanFeatures = foldl (scanStmt true) emptyFeatures

scanBlock :: AstFeatures -> Array JsStmt -> AstFeatures
scanBlock acc stmts = foldl (scanStmt false) acc stmts

scanStmt :: Boolean -> AstFeatures -> JsStmt -> AstFeatures
scanStmt isTop acc = case _ of
  JsConst bs ->
    let
      acc1 =
        if isTop then acc
        else acc { hasLocalConst = true, hasBlockStmt = true }
    in
      foldl
        ( \a (Tuple _ e) ->
            let
              a1 = case e of
                JsArrow _ _ | not isTop -> a { hasLocalArrow = true }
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
      acc1 = if isTop then acc else acc { hasBlockStmt = true }
    in
      scanExpr acc1 e
  JsReturn (Just e) -> scanExpr acc e
  JsReturn Nothing -> acc
  JsIf c t e ->
    scanBlock (scanBlock (scanExpr (acc { hasBranch = true }) c) t) e
  JsWhile c b ->
    scanBlock (scanExpr (acc { hasWhile = true }) c) b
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
      a1 = scanExpr (acc { hasBranch = true }) scrut
      a2 = foldl (\a (Tuple k b) -> scanBlock (scanExpr a k) b) a1 cases
    in
      scanBlock a2 def
  JsBreakLabel _ -> acc

scanExpr :: AstFeatures -> JsExpr -> AstFeatures
scanExpr acc = case _ of
  JsVar q -> scanVar acc q
  JsArray es -> foldl scanArrElem acc es
  JsObject es -> foldl scanObjElem (acc { hasObject = true }) es
  JsArrow _ body -> scanBlock acc body
  JsCall fn args ->
    let
      acc1 = case fn of
        JsArrow _ _ -> acc { hasArrowCall = true }
        JsVar (Qualified _ (JsGenIdent n)) | isCtorHelperName n -> acc { hasCtorCall = true }
        JsProp _ "join" | [ JsArrayVal (JsString "") ] <- args -> acc { hasJoinEmpty = true }
        _ -> acc
    in
      foldl scanArrElem (scanExpr acc1 fn) args
  JsNew fn args -> foldl scanArrElem (scanExpr acc fn) args
  JsRuntimeCall _ args -> foldl scanExpr acc args
  JsIntrinsic _ args -> foldl scanExpr acc args
  JsProp obj field ->
    scanExpr (if field == "_1" then acc { hasField1 = true } else acc) obj
  JsIndex obj idx -> scanExpr (scanExpr acc obj) idx
  JsUnary _ e -> scanExpr acc e
  JsBinary _ a b -> scanExpr (scanExpr (acc { hasBinary = true }) a) b
  JsTernary c t f -> scanExpr (scanExpr (scanExpr (acc { hasBranch = true }) c) t) f
  JsAssign a b -> scanExpr (scanExpr acc a) b
  JsSeq es -> foldl scanExpr acc es
  JsPure e -> scanExpr acc e
  JsComment label e ->
    scanExpr (if label == "Left" || label == "Right" then acc { hasEitherCtor = true } else acc) e
  _ -> acc
  where
  scanVar a = case _ of
    Qualified (Just (ModuleName "Data.Ord")) _ -> a { hasDataOrd = true }
    Qualified (Just (ModuleName "Data.Ordering")) _ -> a { hasDataOrd = true }
    Qualified (Just (ModuleName "Data.Either")) _ -> a { hasEitherCtor = true }
    Qualified (Just (ModuleName "Data.Array")) (JsUserIdent (Ident "replicateImpl")) ->
      a { hasReplicate = true }
    _ -> a

  scanArrElem a = case _ of
    JsArrayVal e -> scanExpr a e
    JsArraySpread e -> scanExpr a e

  scanObjElem a = case _ of
    JsObjSpread e -> scanExpr (a { hasObjSpread = true }) e
    JsObjProp k e -> scanExpr (if k == "_1" then a { hasField1 = true } else a) e
