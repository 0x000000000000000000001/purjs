-- | Constructor and tag-guard pattern matchers for `Purjs.JsPass.MaybeDeforest`.
module Purjs.JsPass.MaybeDeforest.CtorMatch
  ( CtorApp
  , extractCtorApp
  , extractIntTag
  , matchTagIf
  , matchGuardTag
  , negateCond
  ) where

import Prelude

import Data.Array as Array
import Data.Maybe (Maybe(..))
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsObjElem(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  )
import Purjs.JsAst.Names (isCtorHelperName)
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))

type CtorApp =
  { tag :: Int
  , fields :: Array JsExpr
  }

negateCond :: JsExpr -> JsExpr
negateCond = case _ of
  JsUnary JsNot e -> e
  JsBinary JsEq a b -> JsBinary JsNotEq a b
  JsBinary JsNotEq a b -> JsBinary JsEq a b
  other -> JsUnary JsNot other

matchGuardTag :: JsIdent -> JsExpr -> Maybe Int
matchGuardTag target = case _ of
  JsBinary JsEq (JsProp (JsVar (Qualified Nothing id)) "tag") tagExpr | id == target ->
    extractIntTag tagExpr
  JsBinary JsEq (JsVar (Qualified Nothing id))
    (JsVar (Qualified (Just (ModuleName "Data.Maybe")) nid))
    | id == target && nid == JsUserIdent (Ident "Nothing") -> Just 0
  JsBinary JsNotEq (JsVar (Qualified Nothing id))
    (JsVar (Qualified (Just (ModuleName "Data.Maybe")) nid))
    | id == target && nid == JsUserIdent (Ident "Nothing") -> Just 1
  _ -> Nothing

extractCtorApp :: JsExpr -> Maybe CtorApp
extractCtorApp = case _ of
  JsCall (JsVar (Qualified (Just (ModuleName "Data.Either")) (JsUserIdent (Ident "Left"))))
    [ JsArrayVal e ] ->
    Just { tag: 0, fields: [ e ] }
  JsCall (JsVar (Qualified (Just (ModuleName "Data.Either")) (JsUserIdent (Ident "Right"))))
    [ JsArrayVal e ] ->
    Just { tag: 1, fields: [ e ] }
  JsCall (JsVar (Qualified (Just (ModuleName "Data.Maybe")) (JsUserIdent (Ident "Just"))))
    [ JsArrayVal e ] ->
    Just { tag: 1, fields: [ e ] }
  JsCall (JsVar (Qualified _ (JsGenIdent ctorName))) args
    | isCtorHelperName ctorName
    , Just { head: JsArrayVal (JsComment _ (JsInt tag)), tail } <- Array.uncons args -> do
        fields <- traverse
          ( case _ of
              JsArrayVal e -> Just e
              JsArraySpread _ -> Nothing
          )
          tail
        Just { tag, fields }
  JsObject elems -> extractObjectCtor elems
  JsVar (Qualified (Just (ModuleName "Data.Maybe")) id)
    | id == JsUserIdent (Ident "Nothing") -> Just { tag: 0, fields: [] }
  _ -> Nothing

extractObjectCtor :: Array JsObjElem -> Maybe CtorApp
extractObjectCtor elems = case Array.uncons elems of
  Just { head: JsObjProp "tag" tagExpr, tail } -> do
    tag <- extractIntTag tagExpr
    fields <- traverseObjFields 1 tail
    Just { tag, fields }
  _ -> case elems of
    [ JsObjProp "_1" v ] -> Just { tag: 1, fields: [ v ] }
    _ -> Nothing

traverseObjFields :: Int -> Array JsObjElem -> Maybe (Array JsExpr)
traverseObjFields start elems = go start elems []
  where
  go idx rem acc = case Array.uncons rem of
    Nothing -> Just acc
    Just { head: JsObjProp k v, tail }
      | k == ("_" <> show idx) -> go (idx + 1) tail (Array.snoc acc v)
    _ -> Nothing

extractIntTag :: JsExpr -> Maybe Int
extractIntTag = case _ of
  JsInt n -> Just n
  JsComment _ (JsInt n) -> Just n
  _ -> Nothing

matchTagIf :: JsIdent -> JsStmt -> Maybe (Tuple Int (Array JsStmt))
matchTagIf target = case _ of
  JsIf guard body [] -> do
    tag <- matchGuardTag target guard
    Just (Tuple tag body)
  _ -> Nothing
