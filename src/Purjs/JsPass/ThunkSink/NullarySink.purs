-- | Nullary thunk sinking (`const t = () => body; ... t() ...`) for
-- | `Purjs.JsPass.ThunkSink`.
module Purjs.JsPass.ThunkSink.NullarySink
  ( sinkPureThunks
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NEA
import Data.Foldable (all)
import Data.Maybe (Maybe(..), maybe)
import Data.Set as Set
import Data.Tuple (Tuple(..), fst)
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  )
import Purjs.JsPass.AstUtil (countLocalRefsStmts, localRefsInStmts)
import Purjs.JsPass.Scope (allBoundInStmts, disjointRenderedNames)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

-- | Inline single-use non-escaping nullary thunk `const t = () => body;` directly
-- | at its sole `t()` call site as `(() => body)()` when neither `t` nor any free
-- | variable of `body` is shadowed in `rest`.
sinkPureThunks :: Array JsStmt -> Array JsStmt
sinkPureThunks stmts = go 0 []
  where
  len = Array.length stmts

  go ix acc
    | ix >= len = acc
    | otherwise = case Array.index stmts ix of
        Nothing -> acc
        Just stmt@(JsConst bs)
          | [ Tuple thunkId (JsArrow [] body) ] <- NEA.toArray bs
          , rest <- Array.drop (ix + 1) stmts
          , countLocalRefsStmts thunkId body == 0
          , countLocalRefsStmts thunkId acc == 0
          , countLocalRefsStmts thunkId rest == 1
          , boundRest <- allBoundInStmts rest
          , disjointRenderedNames (Set.singleton thunkId) boundRest
          , onlyNullaryCalls thunkId rest
          , freeVars <- localRefsInStmts body
          , disjointRenderedNames freeVars boundRest ->
              acc <> sinkPureThunks (replaceNullaryCalls thunkId (JsCall (JsArrow [] body) []) rest)
          | otherwise -> go (ix + 1) (Array.snoc acc stmt)
        Just stmt -> go (ix + 1) (Array.snoc acc stmt)

onlyNullaryCalls :: JsIdent -> Array JsStmt -> Boolean
onlyNullaryCalls target = all checkStmt
  where
  checkStmt = case _ of
    JsConst bs -> all (\(Tuple _ e) -> checkExpr e) bs
    JsLet bs -> all (\(Tuple _ mb) -> maybe true checkExpr mb) bs
    JsExprStmt e -> checkExpr e
    JsReturn Nothing -> true
    JsReturn (Just e) -> checkExpr e
    JsIf c t f -> checkExpr c && all checkStmt t && all checkStmt f
    JsWhile c b -> checkExpr c && all checkStmt b
    JsFor r ->
      checkExpr r.initExpr && maybe true (\(Tuple _ e) -> checkExpr e) r.endIdent
        &&
          ( r.initIdent == target || map fst r.endIdent == Just target
              || (checkExpr r.cond && checkExpr r.step && all checkStmt r.body)
          )
    JsForIn r -> checkExpr r.objExpr && (r.keyIdent == target || all checkStmt r.body)
    JsLabeled _ b -> all checkStmt b
    JsSwitch scrut cases def ->
      checkExpr scrut
        && all (\(Tuple k b) -> checkExpr k && all checkStmt b) cases
        && all checkStmt def
    _ -> true

  checkExpr = case _ of
    JsCall (JsVar (Qualified Nothing id)) [] | id == target -> true
    JsVar (Qualified Nothing id) | id == target -> false
    JsRuntimeCall _ args -> all checkExpr args
    JsIntrinsic _ args -> all checkExpr args
    JsArray es -> all (checkExpr <<< arrE) es
    JsObject es -> all (checkExpr <<< objE) es
    JsProp e _ -> checkExpr e
    JsIndex a b -> checkExpr a && checkExpr b
    JsCall fn args -> checkExpr fn && all (checkExpr <<< arrE) args
    JsNew fn args -> checkExpr fn && all (checkExpr <<< arrE) args
    JsArrow ps b -> Array.elem target ps || all checkStmt b
    JsUnary _ e -> checkExpr e
    JsBinary _ a b -> checkExpr a && checkExpr b
    JsTernary c t f -> checkExpr c && checkExpr t && checkExpr f
    JsAssign a b -> checkExpr a && checkExpr b
    JsSeq es -> all checkExpr es
    JsPure e -> checkExpr e
    JsComment _ e -> checkExpr e
    _ -> true

replaceNullaryCalls :: JsIdent -> JsExpr -> Array JsStmt -> Array JsStmt
replaceNullaryCalls target repl = map rwStmt
  where
  rwStmt = case _ of
    JsConst bs -> JsConst (map (\(Tuple id e) -> Tuple id (rwExpr e)) bs)
    JsLet bs -> JsLet (map (\(Tuple id mb) -> Tuple id (map rwExpr mb)) bs)
    JsExprStmt e -> JsExprStmt (rwExpr e)
    JsReturn mb -> JsReturn (map rwExpr mb)
    JsIf c t f -> JsIf (rwExpr c) (map rwStmt t) (map rwStmt f)
    JsWhile c b -> JsWhile (rwExpr c) (map rwStmt b)
    JsFor r ->
      let
        shadowed = r.initIdent == target || map fst r.endIdent == Just target
      in
        JsFor r
          { initExpr = rwExpr r.initExpr
          , endIdent = map (\(Tuple id e) -> Tuple id (rwExpr e)) r.endIdent
          , cond = if shadowed then r.cond else rwExpr r.cond
          , step = if shadowed then r.step else rwExpr r.step
          , body = if shadowed then r.body else map rwStmt r.body
          }
    JsForIn r -> JsForIn r
      { objExpr = rwExpr r.objExpr
      , body = if r.keyIdent == target then r.body else map rwStmt r.body
      }
    JsLabeled l b -> JsLabeled l (map rwStmt b)
    JsSwitch scrut cases def ->
      JsSwitch (rwExpr scrut)
        (map (\(Tuple k b) -> Tuple (rwExpr k) (map rwStmt b)) cases)
        (map rwStmt def)
    other -> other

  rwExpr = case _ of
    JsCall (JsVar (Qualified Nothing id)) [] | id == target -> repl
    JsRuntimeCall h args -> JsRuntimeCall h (map rwExpr args)
    JsIntrinsic op args -> JsIntrinsic op (map rwExpr args)
    JsArray es -> JsArray (map rwArr es)
    JsObject es -> JsObject (map rwObj es)
    JsProp e p -> JsProp (rwExpr e) p
    JsIndex a b -> JsIndex (rwExpr a) (rwExpr b)
    JsCall fn args -> JsCall (rwExpr fn) (map rwArr args)
    JsNew fn args -> JsNew (rwExpr fn) (map rwArr args)
    JsArrow ps b -> if Array.elem target ps then JsArrow ps b else JsArrow ps (map rwStmt b)
    JsUnary op e -> JsUnary op (rwExpr e)
    JsBinary op a b -> JsBinary op (rwExpr a) (rwExpr b)
    JsTernary c t f -> JsTernary (rwExpr c) (rwExpr t) (rwExpr f)
    JsAssign a b -> JsAssign (rwExpr a) (rwExpr b)
    JsSeq es -> JsSeq (map rwExpr es)
    JsPure e -> JsPure (rwExpr e)
    JsComment l e -> JsComment l (rwExpr e)
    other -> other

  rwArr = case _ of
    JsArrayVal e -> JsArrayVal (rwExpr e)
    JsArraySpread e -> JsArraySpread (rwExpr e)

  rwObj = case _ of
    JsObjProp k e -> JsObjProp k (rwExpr e)
    JsObjSpread e -> JsObjSpread (rwExpr e)

arrE :: JsArrayElem -> JsExpr
arrE = case _ of
  JsArrayVal e -> e
  JsArraySpread e -> e

objE :: JsObjElem -> JsExpr
objE = case _ of
  JsObjProp _ e -> e
  JsObjSpread e -> e
