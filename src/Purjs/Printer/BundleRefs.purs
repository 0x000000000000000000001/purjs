-- | Top-level statement purity and binding/reference extraction for
-- | `Purjs.Printer.BundleShake`.
module Purjs.Printer.BundleRefs
  ( BundleStmt
  , buildBundleStmt
  ) where

import Prelude

import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all, foldl)
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..), fst)
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsExpr(..)
  , JsObjElem(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  , identToString
  )
import Purjs.Printer.Emit (buildModVarMap, printStmtWith)
import Purjs.RuntimeNames as RN
import PureScript.Backend.Optimizer.CoreFn (ModuleName(..), Qualified(..))

type BundleStmt =
  { idents :: Array String
  , isPure :: Boolean
  , localRefs :: Array String
  , modRefs :: Array { mod :: String, ident :: String }
  , usesForeign :: Boolean
  , runtimeHelpers :: Array String
  , code :: String
  }

buildBundleStmt :: Array ModuleName -> JsStmt -> BundleStmt
buildBundleStmt imports stmt =
  let
    modVars = buildModVarMap imports
    idents = stmtDeclaredNames stmt
    isPure = isPureTopStmt stmt
    refs = goStmtRefs Set.empty emptyRefAcc stmt
  in
    { idents
    , isPure
    , localRefs: Set.toUnfoldable refs.locals
    , modRefs: map (\(Tuple m i) -> { mod: m, ident: i }) (Set.toUnfoldable refs.mods)
    , usesForeign: refs.usesForeign
    , runtimeHelpers: Set.toUnfoldable refs.helpers
    , code: printStmtWith modVars 0 stmt
    }

stmtDeclaredNames :: JsStmt -> Array String
stmtDeclaredNames = case _ of
  JsConst bs -> map (identToString <<< fst) (NonEmptyArray.toArray bs)
  JsLet bs -> map (identToString <<< fst) (NonEmptyArray.toArray bs)
  _ -> []

isPureTopStmt :: JsStmt -> Boolean
isPureTopStmt = case _ of
  JsConst bs -> all (\(Tuple _ e) -> isPureTopExpr e) (NonEmptyArray.toArray bs)
  _ -> false

isPureTopExpr :: JsExpr -> Boolean
isPureTopExpr = case _ of
  JsVar _ -> true
  JsForeignVar _ -> true
  JsRuntimeRef _ -> true
  JsRuntimeCall h _ -> h == RN.bindingHelper
  JsGlobal _ -> true
  JsInt _ -> true
  JsNumber _ -> true
  JsString _ -> true
  JsBool _ -> true
  JsNull -> true
  JsUndefined -> true
  JsArrow _ _ -> true
  JsPure _ -> true
  JsIntrinsic _ args -> all isPureTopExpr args
  JsComment _ e -> isPureTopExpr e
  JsArray es -> all (\el -> isPureTopExpr (arrElemExpr el)) es
  JsObject es -> all (\el -> isPureTopExpr (objElemExpr el)) es
  JsProp (JsVar _) _ -> true
  JsProp (JsProp (JsVar _) _) _ -> true
  JsUnary JsDelete _ -> false
  JsUnary _ e -> isPureTopExpr e
  JsBinary _ a b -> isPureTopExpr a && isPureTopExpr b
  JsTernary c t f -> isPureTopExpr c && isPureTopExpr t && isPureTopExpr f
  _ -> false

arrElemExpr :: JsArrayElem -> JsExpr
arrElemExpr = case _ of
  JsArrayVal e -> e
  JsArraySpread e -> e

objElemExpr :: JsObjElem -> JsExpr
objElemExpr = case _ of
  JsObjProp _ e -> e
  JsObjSpread e -> e

type RefAcc =
  { locals :: Set String
  , mods :: Set (Tuple String String)
  , usesForeign :: Boolean
  , helpers :: Set String
  }

emptyRefAcc :: RefAcc
emptyRefAcc = { locals: Set.empty, mods: Set.empty, usesForeign: false, helpers: Set.empty }

goBlockRefs :: Set String -> RefAcc -> Array JsStmt -> RefAcc
goBlockRefs b acc stmts =
  let
    b1 = foldl (\s st -> foldl (flip Set.insert) s (stmtDeclaredNames st)) b stmts
  in
    foldl (goStmtRefs b1) acc stmts

goStmtRefs :: Set String -> RefAcc -> JsStmt -> RefAcc
goStmtRefs b acc = case _ of
  JsConst bs -> foldl (\a (Tuple _ e) -> goExprRefs b a e) acc (NonEmptyArray.toArray bs)
  JsLet bs -> foldl (\a (Tuple _ mb) -> maybeAcc (goExprRefs b) a mb) acc (NonEmptyArray.toArray bs)
  JsExprStmt e -> goExprRefs b acc e
  JsReturn mb -> maybeAcc (goExprRefs b) acc mb
  JsIf c t f -> goBlockRefs b (goBlockRefs b (goExprRefs b acc c) t) f
  JsWhile c body -> goBlockRefs b (goExprRefs b acc c) body
  JsFor r ->
    let
      b1 = Set.insert (identToString r.initIdent)
        ( case r.endIdent of
            Just (Tuple eid _) -> Set.insert (identToString eid) b
            Nothing -> b
        )
      a1 = goExprRefs b acc r.initExpr
      a2 = case r.endIdent of
        Just (Tuple _ e) -> goExprRefs b a1 e
        Nothing -> a1
    in
      goBlockRefs b1 (goExprRefs b1 (goExprRefs b1 a2 r.cond) r.step) r.body
  JsForIn r ->
    goBlockRefs (Set.insert (identToString r.keyIdent) b) (goExprRefs b acc r.objExpr) r.body
  JsLabeled _ body -> goBlockRefs b acc body
  JsSwitch scrut cases def ->
    let
      a1 = goExprRefs b acc scrut
      a2 = foldl (\a (Tuple k body) -> goBlockRefs b (goExprRefs b a k) body) a1 cases
    in
      goBlockRefs b a2 def
  _ -> acc
  where
  maybeAcc f a = case _ of
    Nothing -> a
    Just x -> f a x

goExprRefs :: Set String -> RefAcc -> JsExpr -> RefAcc
goExprRefs b acc = case _ of
  JsVar (Qualified Nothing id) ->
    let
      s = identToString id
    in
      if Set.member s b then acc else acc { locals = Set.insert s acc.locals }
  JsVar (Qualified (Just (ModuleName mn)) id) ->
    acc { mods = Set.insert (Tuple mn (identToString id)) acc.mods }
  JsForeignVar _ -> acc { usesForeign = true }
  JsRuntimeRef h -> acc { helpers = Set.insert h acc.helpers }
  JsRuntimeCall h args ->
    foldl (goExprRefs b) (acc { helpers = Set.insert h acc.helpers }) args
  JsIntrinsic _ args -> foldl (goExprRefs b) acc args
  JsArray es -> foldl (\a el -> goExprRefs b a (arrElemExpr el)) acc es
  JsObject es -> foldl (\a el -> goExprRefs b a (objElemExpr el)) acc es
  JsProp e _ -> goExprRefs b acc e
  JsIndex x y -> goExprRefs b (goExprRefs b acc x) y
  JsCall fn args -> foldl (\a el -> goExprRefs b a (arrElemExpr el)) (goExprRefs b acc fn) args
  JsNew fn args -> foldl (\a el -> goExprRefs b a (arrElemExpr el)) (goExprRefs b acc fn) args
  JsArrow params body ->
    goBlockRefs (foldl (\s p -> Set.insert (identToString p) s) b params) acc body
  JsUnary _ e -> goExprRefs b acc e
  JsBinary _ x y -> goExprRefs b (goExprRefs b acc x) y
  JsTernary c t f -> goExprRefs b (goExprRefs b (goExprRefs b acc c) t) f
  JsAssign x y -> goExprRefs b (goExprRefs b acc x) y
  JsSeq es -> foldl (goExprRefs b) acc es
  JsPure e -> goExprRefs b acc e
  JsComment _ e -> goExprRefs b acc e
  _ -> acc
