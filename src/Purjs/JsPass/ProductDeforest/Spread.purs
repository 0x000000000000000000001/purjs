-- | Pure object-spread deforestation helper for `Purjs.JsPass.ProductDeforest`.
-- | Collapses `{ ...{ a: 1 }, b: 2 }` and single-use `const tmp = { a: 1 }; { ...tmp, b: 2 }`
-- | into a single flat object literal.
module Purjs.JsPass.ProductDeforest.Spread
  ( matchPureObjSpreadAlias
  , simplifyObjSpreads
  , simplifyObjSpreadsOpt
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..), maybe)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  )
import Purjs.JsPass.AstUtil (isPureExpr, localRefsInExpr, substStmts)
import Purjs.JsPass.Scope (allBoundInStmts)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

simplifyObjSpreads :: JsExpr -> JsExpr
simplifyObjSpreads expr = case simplifyObjSpreadsOpt expr of
  Just e' -> e'
  Nothing -> expr

simplifyObjSpreadsOpt :: JsExpr -> Maybe JsExpr
simplifyObjSpreadsOpt = case _ of
  JsObject elems | Array.any isInlineableSpread elems ->
    Just (JsObject (dedupOverwrittenProps (Array.concatMap expandElem elems)))
  _ -> Nothing
  where
  isInlineableSpread = case _ of
    JsObjSpread (JsObject inner) -> Array.all isPureProp inner
    _ -> false

  isPureProp = case _ of
    JsObjProp _ e -> isPureExpr e
    JsObjSpread _ -> false

  expandElem = case _ of
    JsObjSpread (JsObject inner) | Array.all isPureProp inner -> inner
    other -> [ other ]

dedupOverwrittenProps :: Array JsObjElem -> Array JsObjElem
dedupOverwrittenProps elems =
  let
    step (Tuple seen acc) el = case el of
      JsObjProp k e
        | Array.elem k seen && isPureExpr e -> Tuple seen acc
        | otherwise -> Tuple (Array.snoc seen k) (Array.cons el acc)
      JsObjSpread _ -> Tuple [] (Array.cons el acc)
  in
    case Array.foldr (\el st -> step st el) (Tuple [] []) elems of
      Tuple _ out -> out

-- | Inline `const id = { k1: e1, ... }` (including `{}`) when `id` is used
-- | exclusively as a spread `{ ...id, ... }` in pure object literals, OR
-- | eliminate `const id = { ...src }` when `id` is only read via safe own-key
-- | field projections `id.k` and `src` is an unmutated local variable.
matchPureObjSpreadAlias :: JsStmt -> Array JsStmt -> Maybe (Array JsStmt)
matchPureObjSpreadAlias stmt rest = case stmt of
  JsConst bs
    | [ Tuple id (JsObject [ JsObjSpread src@(JsVar (Qualified Nothing srcId)) ]) ] <-
        NonEmptyArray.toArray bs
    , id /= srcId
    , onlySafeShallowReads id srcId rest
    , not (Set.member srcId (allBoundInStmts rest)) ->
        Just (substStmts id src rest)
  JsConst bs
    | [ Tuple id rhs@(JsObject elems) ] <- NonEmptyArray.toArray bs
    , Array.all isPureObjProp elems
    , countSpreadOnlyRefs id rest == 1 ->
        let
          innerBound = allBoundInStmts rest
          captured = not (Set.isEmpty (Set.intersection innerBound (localRefsInExpr rhs)))
        in
          if not captured then Just (substStmts id rhs rest)
          else Nothing
  _ -> Nothing
  where
  isPureObjProp = case _ of
    JsObjProp _ e -> isPureExpr e
    JsObjSpread _ -> false

onlySafeShallowReads :: JsIdent -> JsIdent -> Array JsStmt -> Boolean
onlySafeShallowReads target srcId = Array.all checkStmt
  where
  checkStmt = case _ of
    JsConst bs -> Array.all (\(Tuple _ e) -> checkExpr e) (NonEmptyArray.toArray bs)
    JsLet bs -> Array.all (\(Tuple _ mb) -> maybe true checkExpr mb) (NonEmptyArray.toArray bs)
    JsExprStmt e -> checkExpr e
    JsReturn mb -> maybe true checkExpr mb
    JsIf c t f -> checkExpr c && Array.all checkStmt t && Array.all checkStmt f
    JsWhile c b -> checkExpr c && Array.all checkStmt b
    JsFor r ->
      checkExpr r.initExpr && maybe true (\(Tuple _ e) -> checkExpr e) r.endIdent
        && checkExpr r.cond
        && checkExpr r.step
        && Array.all checkStmt r.body
    JsForIn r ->
      checkExpr r.objExpr && (r.keyIdent == target || Array.all checkStmt r.body)
    _ -> true

  checkExpr = case _ of
    JsProp (JsVar (Qualified Nothing id)) k | id == target -> isSafeShallowKey k
    JsVar (Qualified Nothing id) | id == target -> false
    JsAssign (JsVar (Qualified Nothing id)) _ | id == srcId || id == target -> false
    JsAssign (JsProp (JsVar (Qualified Nothing id)) _) _ | id == srcId || id == target -> false
    JsAssign (JsIndex (JsVar (Qualified Nothing id)) _) _ | id == srcId || id == target -> false
    JsAssign a b -> checkExpr a && checkExpr b
    JsUnary JsDelete (JsProp (JsVar (Qualified Nothing id)) _) | id == srcId || id == target ->
      false
    JsUnary JsDelete (JsIndex (JsVar (Qualified Nothing id)) _) | id == srcId || id == target ->
      false
    JsUnary _ e -> checkExpr e
    JsRuntimeCall _ args -> Array.all checkExpr args
    JsIntrinsic _ args -> Array.all checkExpr args
    JsArray elems -> Array.all checkArr elems
    JsObject elems -> Array.all checkObj elems
    JsProp e _ -> checkExpr e
    JsIndex a b -> checkExpr a && checkExpr b
    JsCall fn args -> checkExpr fn && Array.all checkArr args
    JsNew fn args -> checkExpr fn && Array.all checkArr args
    JsArrow ps b -> Array.elem target ps || Array.all checkStmt b
    JsBinary _ a b -> checkExpr a && checkExpr b
    JsTernary c t f -> checkExpr c && checkExpr t && checkExpr f
    JsSeq es -> Array.all checkExpr es
    JsPure e -> checkExpr e
    JsComment _ e -> checkExpr e
    _ -> true

  checkArr = case _ of
    JsArrayVal e -> checkExpr e
    JsArraySpread e -> checkExpr e

  checkObj = case _ of
    JsObjSpread e -> checkExpr e
    JsObjProp _ e -> checkExpr e

  isSafeShallowKey k =
    k /= "__proto__" && k /= "constructor" && k /= "toString" && k /= "valueOf"
      && k /= "hasOwnProperty"

countSpreadOnlyRefs :: JsIdent -> Array JsStmt -> Int
countSpreadOnlyRefs target stmts =
  let
    st = foldl countStmt { ok: true, n: 0 } stmts
  in
    if st.ok then st.n else 0
  where
  countStmt acc stmt
    | not acc.ok = acc
    | otherwise = case stmt of
        JsConst bs -> foldl (\a (Tuple _ e) -> countExpr a e) acc (NonEmptyArray.toArray bs)
        JsLet bs -> foldl (\a (Tuple _ mb) -> maybe a (countExpr a) mb) acc
          (NonEmptyArray.toArray bs)
        JsExprStmt e -> countExpr acc e
        JsReturn mb -> maybe acc (countExpr acc) mb
        JsIf c t f -> foldl countStmt (foldl countStmt (countExpr acc c) t) f
        JsWhile c b -> foldl countStmt (countExpr acc c) b
        JsFor r -> foldl countStmt
          ( countExpr
              ( countExpr
                  (maybe (countExpr acc r.initExpr) (\(Tuple _ e) -> countExpr acc e) r.endIdent)
                  r.cond
              )
              r.step
          )
          r.body
        JsForIn r ->
          if r.keyIdent == target then countExpr acc r.objExpr
          else foldl countStmt (countExpr acc r.objExpr) r.body
        _ -> acc

  countExpr acc = case _ of
    JsObject elems -> foldl countObj acc elems
    JsVar (Qualified Nothing id) | id == target -> acc { ok = false }
    JsRuntimeCall _ args -> foldl countExpr acc args
    JsIntrinsic _ args -> foldl countExpr acc args
    JsArray elems -> foldl countArr acc elems
    JsProp e _ -> countExpr acc e
    JsIndex a b -> countExpr (countExpr acc a) b
    JsCall fn args -> foldl countArr (countExpr acc fn) args
    JsNew fn args -> foldl countArr (countExpr acc fn) args
    JsArrow ps b -> if Array.elem target ps then acc else foldl countStmt acc b
    JsUnary _ e -> countExpr acc e
    JsBinary _ a b -> countExpr (countExpr acc a) b
    JsTernary c t f -> countExpr (countExpr (countExpr acc c) t) f
    JsAssign a b -> countExpr (countExpr acc a) b
    JsSeq es -> foldl countExpr acc es
    JsPure e -> countExpr acc e
    JsComment _ e -> countExpr acc e
    _ -> acc

  countArr acc = case _ of
    JsArrayVal e -> countExpr acc e
    JsArraySpread e -> countExpr acc e

  countObj acc = case _ of
    JsObjSpread (JsVar (Qualified Nothing id)) | id == target -> acc { n = acc.n + 1 }
    JsObjSpread e -> countExpr acc e
    JsObjProp _ e -> countExpr acc e
