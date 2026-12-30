-- | Shared AST analysis, purity, mutation, control-flow, and traversal
-- | utilities for `Purjs.JsPass`.
module Purjs.JsPass.AstUtil
  ( isPureExpr
  , isLiteralExpr
  , isImmutablePureExpr
  , isSimpleAtom
  , localRefsInExpr
  , localRefsInStmt
  , localRefsInStmts
  , countLocalRefsExpr
  , countLocalRefsStmts
  , mutatedVarsInStmts
  , module Walk
  , module WalkOpt
  ) where

import Prelude

import Data.Array as Array
import Data.Foldable (all, foldl)
import Data.Maybe (Maybe(..), maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..), snd)
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  )
import Purjs.JsPass.AstUtil.Walk
  ( cannotFallThrough
  , declaredInStmts
  , endsWithControlTransfer
  , hasReturnInStmts
  , hasUnlabeledBreak
  , mapBlocksBottomUp
  , mapBlocksBottomUpWithParams
  , mapExprsBottomUp
  , substExpr
  , substStmts
  ) as Walk
import Purjs.JsPass.AstUtil.WalkOpt
  ( mapArrayOpt
  , mapBlocksBottomUpOpt
  , mapBlocksBottomUpWithParamsOpt
  , mapExprsBottomUpOpt
  ) as WalkOpt
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

-- | Conservatively true when evaluating the expression has no observable side
-- | effects and cannot throw. Used by dead-local elimination and IIFE cleanup.
isPureExpr :: JsExpr -> Boolean
isPureExpr = case _ of
  JsVar _ -> true
  JsForeignVar _ -> true
  JsRuntimeRef _ -> true
  JsGlobal _ -> true
  JsInt _ -> true
  JsNumber _ -> true
  JsString _ -> true
  JsBool _ -> true
  JsNull -> true
  JsUndefined -> true
  JsArrow _ _ -> true
  JsPure _ -> true
  JsIntrinsic _ args -> all isPureExpr args
  JsComment _ e -> isPureExpr e
  JsArray elems -> all isPureArrayElem elems
  JsObject elems -> all isPureObjElem elems
  JsProp (JsVar _) _ -> true
  JsProp (JsProp (JsVar _) _) _ -> true
  JsUnary JsDelete _ -> false
  JsUnary _ e -> isPureExpr e
  JsBinary _ a b -> isPureExpr a && isPureExpr b
  JsTernary c t f -> isPureExpr c && isPureExpr t && isPureExpr f
  _ -> false
  where
  isPureArrayElem = case _ of
    JsArrayVal e -> isPureExpr e
    JsArraySpread e -> isPureExpr e

  isPureObjElem = case _ of
    JsObjProp _ e -> isPureExpr e
    JsObjSpread e -> isPureExpr e

-- | True for compile-time constant primitive literals.
isLiteralExpr :: JsExpr -> Boolean
isLiteralExpr = case _ of
  JsInt _ -> true
  JsNumber _ -> true
  JsString _ -> true
  JsBool _ -> true
  JsNull -> true
  JsUndefined -> true
  JsComment _ e -> isLiteralExpr e
  _ -> false

-- | True when `e` is pure, cannot throw, reads no mutable heap state
-- | (`JsIndex`, `JsProp`, `JsCall`, `JsNew`), allocates no mutable container,
-- | and references no identifier in `mutated`.
isImmutablePureExpr :: Set JsIdent -> JsExpr -> Boolean
isImmutablePureExpr mutated = go
  where
  go = case _ of
    JsVar (Qualified Nothing id) -> not (Set.member id mutated)
    JsVar (Qualified (Just _) _) -> true
    JsForeignVar _ -> true
    JsRuntimeRef _ -> true
    JsGlobal _ -> true
    JsInt _ -> true
    JsNumber _ -> true
    JsString _ -> true
    JsBool _ -> true
    JsNull -> true
    JsUndefined -> true
    JsIntrinsic _ args -> all go args
    JsUnary JsDelete _ -> false
    JsUnary _ e -> go e
    JsBinary JsInstanceOf _ _ -> false
    JsBinary _ a b -> go a && go b
    JsTernary c t f -> go c && go t && go f
    JsComment _ e -> go e
    _ -> false

-- | True for zero-cost atomic expressions safe to duplicate freely.
isSimpleAtom :: JsExpr -> Boolean
isSimpleAtom = case _ of
  JsVar _ -> true
  JsInt _ -> true
  JsNumber _ -> true
  JsString _ -> true
  JsBool _ -> true
  JsNull -> true
  JsUndefined -> true
  JsComment _ e -> isSimpleAtom e
  _ -> false

localRefsInStmts :: Array JsStmt -> Set JsIdent
localRefsInStmts stmts = addLocalRefsStmts Set.empty stmts

localRefsInStmt :: JsStmt -> Set JsIdent
localRefsInStmt stmt = addLocalRefsStmt Set.empty stmt

localRefsInExpr :: JsExpr -> Set JsIdent
localRefsInExpr expr = addLocalRefsExpr Set.empty expr

addLocalRefsStmts :: Set JsIdent -> Array JsStmt -> Set JsIdent
addLocalRefsStmts acc stmts = foldl addLocalRefsStmt acc stmts

addLocalRefsStmt :: Set JsIdent -> JsStmt -> Set JsIdent
addLocalRefsStmt acc = case _ of
  JsConst bs ->
    foldl (\a (Tuple _ e) -> addLocalRefsExpr a e) acc bs
  JsLet bs ->
    foldl
      ( \a (Tuple _ mb) -> case mb of
          Nothing -> a
          Just e -> addLocalRefsExpr a e
      )
      acc
      bs
  JsExprStmt e -> addLocalRefsExpr acc e
  JsReturn Nothing -> acc
  JsReturn (Just e) -> addLocalRefsExpr acc e
  JsIf c t f ->
    addLocalRefsStmts (addLocalRefsStmts (addLocalRefsExpr acc c) t) f
  JsWhile c b -> addLocalRefsStmts (addLocalRefsExpr acc c) b
  JsFor r ->
    let
      a1 = addLocalRefsExpr acc r.initExpr
      a2 = case r.endIdent of
        Nothing -> a1
        Just (Tuple _ e) -> addLocalRefsExpr a1 e
    in
      addLocalRefsStmts (addLocalRefsExpr (addLocalRefsExpr a2 r.cond) r.step) r.body
  JsForIn r ->
    let
      a1 = addLocalRefsExpr acc r.objExpr
      inner = addLocalRefsStmts Set.empty r.body
      pruned = Set.delete r.keyIdent inner
    in
      if Set.isEmpty pruned then a1 else Set.union a1 pruned
  JsLabeled _ b -> addLocalRefsStmts acc b
  JsSwitch s cs d ->
    foldl (\a (Tuple k b) -> addLocalRefsStmts (addLocalRefsExpr a k) b)
      (addLocalRefsStmts (addLocalRefsExpr acc s) d)
      cs
  _ -> acc

addLocalRefsExpr :: Set JsIdent -> JsExpr -> Set JsIdent
addLocalRefsExpr acc = case _ of
  JsVar (Qualified Nothing id) ->
    if Set.member id acc then acc else Set.insert id acc
  JsRuntimeCall _ args -> foldl addLocalRefsExpr acc args
  JsIntrinsic _ args -> foldl addLocalRefsExpr acc args
  JsArray elems -> foldl addArr acc elems
  JsObject elems -> foldl addObj acc elems
  JsProp e _ -> addLocalRefsExpr acc e
  JsIndex a b -> addLocalRefsExpr (addLocalRefsExpr acc a) b
  JsCall fn args -> foldl addArr (addLocalRefsExpr acc fn) args
  JsNew fn args -> foldl addArr (addLocalRefsExpr acc fn) args
  JsArrow params body ->
    if Array.null params then
      addLocalRefsStmts acc body
    else
      let
        inner = addLocalRefsStmts Set.empty body
        pruned = foldl (\s p -> Set.delete p s) inner params
      in
        if Set.isEmpty pruned then acc else Set.union acc pruned
  JsUnary _ e -> addLocalRefsExpr acc e
  JsBinary _ a b -> addLocalRefsExpr (addLocalRefsExpr acc a) b
  JsTernary c t f -> addLocalRefsExpr (addLocalRefsExpr (addLocalRefsExpr acc c) t) f
  JsAssign a b -> addLocalRefsExpr (addLocalRefsExpr acc a) b
  JsSeq es -> foldl addLocalRefsExpr acc es
  JsPure e -> addLocalRefsExpr acc e
  JsComment _ e -> addLocalRefsExpr acc e
  _ -> acc
  where
  addArr a = case _ of
    JsArrayVal e -> addLocalRefsExpr a e
    JsArraySpread e -> addLocalRefsExpr a e

  addObj a = case _ of
    JsObjProp _ e -> addLocalRefsExpr a e
    JsObjSpread e -> addLocalRefsExpr a e

countLocalRefsStmts :: JsIdent -> Array JsStmt -> Int
countLocalRefsStmts target = foldl (\acc s -> acc + countLocalRefsStmt target s) 0

countLocalRefsStmt :: JsIdent -> JsStmt -> Int
countLocalRefsStmt target = case _ of
  JsConst bs -> foldl (\acc (Tuple _ e) -> acc + countLocalRefsExpr target e) 0 bs
  JsLet bs -> foldl (\acc (Tuple _ mb) -> acc + maybe 0 (countLocalRefsExpr target) mb) 0 bs
  JsExprStmt e -> countLocalRefsExpr target e
  JsReturn Nothing -> 0
  JsReturn (Just e) -> countLocalRefsExpr target e
  JsIf c t f -> countLocalRefsExpr target c + countLocalRefsStmts target t + countLocalRefsStmts
    target
    f
  JsWhile c b -> countLocalRefsExpr target c + countLocalRefsStmts target b
  JsFor r ->
    countLocalRefsExpr target r.initExpr
      + maybe 0 (\(Tuple _ e) -> countLocalRefsExpr target e) r.endIdent
      + countLocalRefsExpr target r.cond
      + countLocalRefsExpr target r.step
      + countLocalRefsStmts target r.body
  JsForIn r ->
    countLocalRefsExpr target r.objExpr
      + if r.keyIdent == target then 0 else countLocalRefsStmts target r.body
  JsLabeled _ b -> countLocalRefsStmts target b
  JsSwitch s cs d ->
    countLocalRefsExpr target s + countLocalRefsStmts target d
      + foldl (\a (Tuple k b) -> a + countLocalRefsExpr target k + countLocalRefsStmts target b) 0
          cs
  _ -> 0

countLocalRefsExpr :: JsIdent -> JsExpr -> Int
countLocalRefsExpr target = case _ of
  JsVar (Qualified Nothing id) -> if id == target then 1 else 0
  JsVar (Qualified (Just _) _) -> 0
  JsRuntimeCall _ args -> foldl (\acc e -> acc + countLocalRefsExpr target e) 0 args
  JsIntrinsic _ args -> foldl (\acc e -> acc + countLocalRefsExpr target e) 0 args
  JsArray elems -> foldl (\acc el -> acc + countArr el) 0 elems
  JsObject elems -> foldl (\acc el -> acc + countObj el) 0 elems
  JsProp e _ -> countLocalRefsExpr target e
  JsIndex a b -> countLocalRefsExpr target a + countLocalRefsExpr target b
  JsCall fn args -> countLocalRefsExpr target fn + foldl (\acc el -> acc + countArr el) 0 args
  JsNew fn args -> countLocalRefsExpr target fn + foldl (\acc el -> acc + countArr el) 0 args
  JsArrow params body ->
    if Array.elem target params then 0 else countLocalRefsStmts target body
  JsUnary _ e -> countLocalRefsExpr target e
  JsBinary _ a b -> countLocalRefsExpr target a + countLocalRefsExpr target b
  JsTernary c t f ->
    countLocalRefsExpr target c + countLocalRefsExpr target t + countLocalRefsExpr target f
  JsAssign a b -> countLocalRefsExpr target a + countLocalRefsExpr target b
  JsSeq es -> foldl (\acc e -> acc + countLocalRefsExpr target e) 0 es
  JsPure e -> countLocalRefsExpr target e
  JsComment _ e -> countLocalRefsExpr target e
  _ -> 0
  where
  countArr = case _ of
    JsArrayVal e -> countLocalRefsExpr target e
    JsArraySpread e -> countLocalRefsExpr target e

  countObj = case _ of
    JsObjProp _ e -> countLocalRefsExpr target e
    JsObjSpread e -> countLocalRefsExpr target e

-- | Collect all local identifiers declared with `let`/loop headers or assigned
-- | anywhere inside statements or nested expressions (including `JsConst`,
-- | `JsReturn`, `JsSeq`, `JsCall`, and nested `JsArrow`).
mutatedVarsInStmts :: Array JsStmt -> Set JsIdent
mutatedVarsInStmts = foldl (\acc s -> Set.union acc (mutatedInStmt s)) Set.empty
  where
  mutatedInStmt = case _ of
    JsConst bs -> foldl (\a (Tuple _ e) -> Set.union a (mutatedVarsInExpr e)) Set.empty bs
    JsLet bs ->
      foldl
        ( \a (Tuple id mb) ->
            Set.insert id (maybe a (\e -> Set.union a (mutatedVarsInExpr e)) mb)
        )
        Set.empty
        bs
    JsExprStmt e -> mutatedVarsInExpr e
    JsReturn Nothing -> Set.empty
    JsReturn (Just e) -> mutatedVarsInExpr e
    JsIf c t f ->
      Set.unions [ mutatedVarsInExpr c, mutatedVarsInStmts t, mutatedVarsInStmts f ]
    JsWhile c b -> Set.union (mutatedVarsInExpr c) (mutatedVarsInStmts b)
    JsFor r ->
      Set.insert r.initIdent
        ( Set.unions
            [ mutatedVarsInExpr r.initExpr
            , maybe Set.empty (mutatedVarsInExpr <<< snd) r.endIdent
            , mutatedVarsInExpr r.cond
            , mutatedVarsInExpr r.step
            , mutatedVarsInStmts r.body
            ]
        )
    JsForIn r ->
      Set.insert r.keyIdent (Set.union (mutatedVarsInExpr r.objExpr) (mutatedVarsInStmts r.body))
    JsLabeled _ b -> mutatedVarsInStmts b
    JsSwitch s cs d -> Set.union (mutatedVarsInExpr s)
      ( foldl
          (\a (Tuple k b) -> Set.union a (Set.union (mutatedVarsInExpr k) (mutatedVarsInStmts b)))
          (mutatedVarsInStmts d)
          cs
      )
    _ -> Set.empty

mutatedVarsInExpr :: JsExpr -> Set JsIdent
mutatedVarsInExpr = case _ of
  JsAssign (JsVar (Qualified Nothing id)) rhs -> Set.insert id (mutatedVarsInExpr rhs)
  JsAssign lhs rhs -> Set.union (mutatedVarsInExpr lhs) (mutatedVarsInExpr rhs)
  JsRuntimeCall _ args -> foldl (\a e -> Set.union a (mutatedVarsInExpr e)) Set.empty args
  JsIntrinsic _ args -> foldl (\a e -> Set.union a (mutatedVarsInExpr e)) Set.empty args
  JsArray elems -> foldl (\a el -> Set.union a (mutArr el)) Set.empty elems
  JsObject elems -> foldl (\a el -> Set.union a (mutObj el)) Set.empty elems
  JsProp e _ -> mutatedVarsInExpr e
  JsIndex a b -> Set.union (mutatedVarsInExpr a) (mutatedVarsInExpr b)
  JsCall fn args -> foldl (\a el -> Set.union a (mutArr el)) (mutatedVarsInExpr fn) args
  JsNew fn args -> foldl (\a el -> Set.union a (mutArr el)) (mutatedVarsInExpr fn) args
  JsArrow _ body -> mutatedVarsInStmts body
  JsUnary _ e -> mutatedVarsInExpr e
  JsBinary _ a b -> Set.union (mutatedVarsInExpr a) (mutatedVarsInExpr b)
  JsTernary c t f -> Set.unions [ mutatedVarsInExpr c, mutatedVarsInExpr t, mutatedVarsInExpr f ]
  JsSeq es -> foldl (\a e -> Set.union a (mutatedVarsInExpr e)) Set.empty es
  JsPure e -> mutatedVarsInExpr e
  JsComment _ e -> mutatedVarsInExpr e
  _ -> Set.empty
  where
  mutArr = case _ of
    JsArrayVal e -> mutatedVarsInExpr e
    JsArraySpread e -> mutatedVarsInExpr e
  mutObj = case _ of
    JsObjProp _ e -> mutatedVarsInExpr e
    JsObjSpread e -> mutatedVarsInExpr e
