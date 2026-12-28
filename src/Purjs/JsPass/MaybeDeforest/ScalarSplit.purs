-- | In-place scalar splitting (`const m$ok = cond; const m$v = m$ok ? fe : undefined;`)
-- | for non-escaping 1-nullary + 1-payload ternary ADT allocations across
-- | arbitrary mutations, calls, loops, and multiple consumers.
module Purjs.JsPass.MaybeDeforest.ScalarSplit
  ( tryScalarSplit
  , onlyTagAndField1
  , rewriteTagAndField1
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all)
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  , identToString
  )
import Purjs.JsPass.AstUtil (isPureExpr)
import Purjs.JsPass.MaybeDeforest.CtorMatch (CtorApp, matchGuardTag)
import Purjs.JsPass.MaybeDeforest.Fields (countFieldReads)
import Purjs.JsPass.Scope (allBoundInStmts, pickFresh)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

tryScalarSplit
  :: Set JsIdent
  -> (Array JsStmt -> Array JsStmt)
  -> Int
  -> JsIdent
  -> JsExpr
  -> CtorApp
  -> CtorApp
  -> Array JsStmt
  -> Maybe { nextIx :: Int, emitted :: Array JsStmt }
tryScalarSplit used rw ix tmpId cond ctorT ctorF rest = do
  spec <- case ctorT.fields, ctorF.fields of
    [ fe ], [] -> Just { fieldOnTrue: true, fieldExpr: fe }
    [], [ fe ] -> Just { fieldOnTrue: false, fieldExpr: fe }
    _, _ -> Nothing
  if
    Set.member tmpId (allBoundInStmts rest)
      || not (onlyTagAndField1 tmpId ctorT.tag ctorF.tag rest) then
    Nothing
  else
    let
      okId = pickFresh used (identToString tmpId <> "$ok")
      okVar = JsVar (Qualified Nothing okId)
      okStmt = JsConst (NonEmptyArray.singleton (Tuple okId cond))
      needsVal = countFieldReads tmpId rest /= Map.empty || not (isPureExpr spec.fieldExpr)
      valPair =
        if not needsVal then { stmts: [ okStmt ], valExpr: JsUndefined }
        else
          let
            vId = pickFresh (Set.insert okId used) (identToString tmpId <> "$v")
            vInit =
              if spec.fieldOnTrue then JsTernary okVar spec.fieldExpr JsUndefined
              else JsTernary okVar JsUndefined spec.fieldExpr
          in
            { stmts: [ okStmt, JsConst (NonEmptyArray.singleton (Tuple vId vInit)) ]
            , valExpr: JsVar (Qualified Nothing vId)
            }
      rest' = rewriteTagAndField1 tmpId ctorT.tag ctorF.tag okVar valPair.valExpr rest
    in
      Just
        { nextIx: ix + 1 + Array.length rest
        , emitted: valPair.stmts <> rw rest'
        }

onlyTagAndField1 :: JsIdent -> Int -> Int -> Array JsStmt -> Boolean
onlyTagAndField1 target tagT tagF = all checkStmt
  where
  checkStmt = case _ of
    JsConst bs -> all (\(Tuple _ e) -> checkExpr e) bs
    JsLet bs -> all (\(Tuple _ mb) -> maybe true checkExpr mb) bs
    JsExprStmt e -> checkExpr e
    JsReturn mb -> maybe true checkExpr mb
    JsIf c t f -> checkExpr c && all checkStmt t && all checkStmt f
    JsWhile c b -> checkExpr c && all checkStmt b
    JsFor r ->
      checkExpr r.initExpr && maybe true (\(Tuple _ e) -> checkExpr e) r.endIdent
        && checkExpr r.cond
        && checkExpr r.step
        && (r.initIdent == target || all checkStmt r.body)
    JsForIn r -> checkExpr r.objExpr && (r.keyIdent == target || all checkStmt r.body)
    JsLabeled _ b -> all checkStmt b
    _ -> true

  checkExpr e = case matchGuardTag target e of
    Just tag -> tag == tagT || tag == tagF
    Nothing -> case e of
      JsProp (JsVar (Qualified Nothing id)) "_1" | id == target -> true
      JsVar (Qualified Nothing id) | id == target -> false
      JsRuntimeCall _ args -> all checkExpr args
      JsIntrinsic _ args -> all checkExpr args
      JsArray es -> all (checkExpr <<< arrElemE) es
      JsObject es -> all (checkExpr <<< objElemE) es
      JsProp a _ -> checkExpr a
      JsIndex a b -> checkExpr a && checkExpr b
      JsCall fn args -> checkExpr fn && all (checkExpr <<< arrElemE) args
      JsNew fn args -> checkExpr fn && all (checkExpr <<< arrElemE) args
      JsArrow ps b -> Array.elem target ps || all checkStmt b
      JsUnary _ a -> checkExpr a
      JsBinary _ a b -> checkExpr a && checkExpr b
      JsTernary c t f -> checkExpr c && checkExpr t && checkExpr f
      JsAssign a b -> checkExpr a && checkExpr b
      JsSeq es -> all checkExpr es
      JsPure a -> checkExpr a
      JsComment _ a -> checkExpr a
      _ -> true

rewriteTagAndField1 :: JsIdent -> Int -> Int -> JsExpr -> JsExpr -> Array JsStmt -> Array JsStmt
rewriteTagAndField1 target tagT tagF okVar valVar = map rwStmt
  where
  rwStmt = case _ of
    JsConst bs -> JsConst (map (\(Tuple id e) -> Tuple id (rwExpr e)) bs)
    JsLet bs -> JsLet (map (\(Tuple id mb) -> Tuple id (map rwExpr mb)) bs)
    JsExprStmt e -> JsExprStmt (rwExpr e)
    JsReturn mb -> JsReturn (map rwExpr mb)
    JsIf c t f -> JsIf (rwExpr c) (map rwStmt t) (map rwStmt f)
    JsWhile c b -> JsWhile (rwExpr c) (map rwStmt b)
    JsFor r -> JsFor r
      { initExpr = rwExpr r.initExpr
      , endIdent = map (\(Tuple id e) -> Tuple id (rwExpr e)) r.endIdent
      , cond = rwExpr r.cond
      , step = rwExpr r.step
      , body = if r.initIdent == target then r.body else map rwStmt r.body
      }
    JsForIn r -> JsForIn r
      { objExpr = rwExpr r.objExpr
      , body = if r.keyIdent == target then r.body else map rwStmt r.body
      }
    JsLabeled l b -> JsLabeled l (map rwStmt b)
    other -> other

  rwExpr e = case matchGuardTag target e of
    Just tag | tag == tagT -> okVar
    Just tag | tag == tagF -> JsUnary JsNot okVar
    _ -> case e of
      JsProp (JsVar (Qualified Nothing id)) "_1" | id == target -> valVar
      JsRuntimeCall h args -> JsRuntimeCall h (map rwExpr args)
      JsIntrinsic op args -> JsIntrinsic op (map rwExpr args)
      JsArray es -> JsArray (map rwArrE es)
      JsObject es -> JsObject (map rwObjE es)
      JsProp a p -> JsProp (rwExpr a) p
      JsIndex a b -> JsIndex (rwExpr a) (rwExpr b)
      JsCall fn args -> JsCall (rwExpr fn) (map rwArrE args)
      JsNew fn args -> JsNew (rwExpr fn) (map rwArrE args)
      JsArrow ps b ->
        if Array.elem target ps then JsArrow ps b else JsArrow ps (map rwStmt b)
      JsUnary op a -> JsUnary op (rwExpr a)
      JsBinary op a b -> JsBinary op (rwExpr a) (rwExpr b)
      JsTernary c t f -> JsTernary (rwExpr c) (rwExpr t) (rwExpr f)
      JsAssign a b -> JsAssign (rwExpr a) (rwExpr b)
      JsSeq es -> JsSeq (map rwExpr es)
      JsPure a -> JsPure (rwExpr a)
      JsComment l a -> JsComment l (rwExpr a)
      other -> other

  rwArrE = case _ of
    JsArrayVal a -> JsArrayVal (rwExpr a)
    JsArraySpread a -> JsArraySpread (rwExpr a)

  rwObjE = case _ of
    JsObjProp k a -> JsObjProp k (rwExpr a)
    JsObjSpread a -> JsObjSpread (rwExpr a)

arrElemE :: JsArrayElem -> JsExpr
arrElemE = case _ of
  JsArrayVal e -> e
  JsArraySpread e -> e

objElemE :: JsObjElem -> JsExpr
objElemE = case _ of
  JsObjProp _ e -> e
  JsObjSpread e -> e
