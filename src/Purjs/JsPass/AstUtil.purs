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
  , hasReturnInStmts
  , hasUnlabeledBreak
  , endsWithControlTransfer
  , cannotFallThrough
  , module Walk
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all, any, foldl)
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
  ( declaredInStmts
  , mapBlocksBottomUp
  , mapExprsBottomUp
  , substExpr
  , substStmts
  ) as Walk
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
localRefsInStmts = foldl (\acc s -> Set.union acc (localRefsInStmt s)) Set.empty

localRefsInStmt :: JsStmt -> Set JsIdent
localRefsInStmt = case _ of
  JsConst bs ->
    foldl (\acc (Tuple _ e) -> Set.union acc (localRefsInExpr e)) Set.empty bs
  JsLet bs ->
    foldl
      ( \acc (Tuple _ mb) -> case mb of
          Nothing -> acc
          Just e -> Set.union acc (localRefsInExpr e)
      )
      Set.empty
      bs
  JsExprStmt e -> localRefsInExpr e
  JsReturn Nothing -> Set.empty
  JsReturn (Just e) -> localRefsInExpr e
  JsIf c t f ->
    Set.union (localRefsInExpr c) (Set.union (localRefsInStmts t) (localRefsInStmts f))
  JsWhile c b -> Set.union (localRefsInExpr c) (localRefsInStmts b)
  JsFor r ->
    let
      s1 = localRefsInExpr r.initExpr
      s2 = case r.endIdent of
        Nothing -> Set.empty
        Just (Tuple _ e) -> localRefsInExpr e
      s3 = Set.union (localRefsInExpr r.cond)
        (Set.union (localRefsInExpr r.step) (localRefsInStmts r.body))
    in
      Set.union s1 (Set.union s2 s3)
  JsForIn r ->
    Set.union (localRefsInExpr r.objExpr) (Set.delete r.keyIdent (localRefsInStmts r.body))
  JsLabeled _ b -> localRefsInStmts b
  JsSwitch s cs d ->
    Set.union (localRefsInExpr s)
      ( foldl (\a (Tuple k b) -> Set.union a (Set.union (localRefsInExpr k) (localRefsInStmts b)))
          (localRefsInStmts d)
          cs
      )
  _ -> Set.empty

localRefsInExpr :: JsExpr -> Set JsIdent
localRefsInExpr = case _ of
  JsVar (Qualified Nothing id) -> Set.singleton id
  JsRuntimeCall _ args -> foldl (\acc e -> Set.union acc (localRefsInExpr e)) Set.empty args
  JsIntrinsic _ args -> foldl (\acc e -> Set.union acc (localRefsInExpr e)) Set.empty args
  JsArray elems -> foldl (\acc el -> Set.union acc (refsArrayElem el)) Set.empty elems
  JsObject elems -> foldl (\acc el -> Set.union acc (refsObjElem el)) Set.empty elems
  JsProp e _ -> localRefsInExpr e
  JsIndex a b -> Set.union (localRefsInExpr a) (localRefsInExpr b)
  JsCall fn args ->
    foldl (\acc el -> Set.union acc (refsArrayElem el)) (localRefsInExpr fn) args
  JsNew fn args ->
    foldl (\acc el -> Set.union acc (refsArrayElem el)) (localRefsInExpr fn) args
  JsArrow params body -> Set.difference (localRefsInStmts body) (Set.fromFoldable params)
  JsUnary _ e -> localRefsInExpr e
  JsBinary _ a b -> Set.union (localRefsInExpr a) (localRefsInExpr b)
  JsTernary c t f ->
    Set.union (localRefsInExpr c) (Set.union (localRefsInExpr t) (localRefsInExpr f))
  JsAssign a b -> Set.union (localRefsInExpr a) (localRefsInExpr b)
  JsSeq es -> foldl (\acc e -> Set.union acc (localRefsInExpr e)) Set.empty es
  JsPure e -> localRefsInExpr e
  JsComment _ e -> localRefsInExpr e
  _ -> Set.empty
  where
  refsArrayElem = case _ of
    JsArrayVal e -> localRefsInExpr e
    JsArraySpread e -> localRefsInExpr e

  refsObjElem = case _ of
    JsObjProp _ e -> localRefsInExpr e
    JsObjSpread e -> localRefsInExpr e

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

-- | True if any `JsReturn` occurs directly in the statements (not inside nested `JsArrow`).
hasReturnInStmts :: Array JsStmt -> Boolean
hasReturnInStmts = any hasRet
  where
  hasRet = case _ of
    JsReturn _ -> true
    JsIf _ t f -> hasReturnInStmts t || hasReturnInStmts f
    JsWhile _ b -> hasReturnInStmts b
    JsFor r -> hasReturnInStmts r.body
    JsForIn r -> hasReturnInStmts r.body
    JsLabeled _ b -> hasReturnInStmts b
    JsSwitch _ cs d -> any (\(Tuple _ b) -> hasReturnInStmts b) cs || hasReturnInStmts d
    _ -> false

-- | True if execution cannot fall through past the end of this statement list.
endsWithControlTransfer :: Array JsStmt -> Boolean
endsWithControlTransfer stmts = case Array.last stmts of
  Just (JsReturn _) -> true
  Just JsContinue -> true
  Just JsBreak -> true
  Just (JsBreakLabel _) -> true
  Just (JsExprStmt (JsRuntimeCall "fail" [])) -> true
  Just (JsConst bs) | [ Tuple _ (JsRuntimeCall "fail" []) ] <- NonEmptyArray.toArray bs -> true
  Just (JsIf _ t f) ->
    not (Array.null f) && endsWithControlTransfer t && endsWithControlTransfer f
  Just (JsSwitch _ cs d) ->
    not (Array.null d) && all (\(Tuple _ b) -> endsWithControlTransfer b) cs
      && endsWithControlTransfer d
  _ -> false

-- | True if execution cannot fall through past the end of `stmts`, including
-- | non-breaking `while (true)` TCO loops and exhaustive `if`/`else` chains.
cannotFallThrough :: Array JsStmt -> Boolean
cannotFallThrough stmts =
  endsWithControlTransfer stmts || case Array.last stmts of
    Just (JsWhile (JsBool true) b) -> not (hasUnlabeledBreak b)
    Just (JsIf _ t f) -> not (Array.null f) && cannotFallThrough t && cannotFallThrough f
    Just (JsSwitch _ cs d) ->
      not (Array.null d) && all (\(Tuple _ b) -> cannotFallThrough b) cs && cannotFallThrough d
    _ -> false

hasUnlabeledBreak :: Array JsStmt -> Boolean
hasUnlabeledBreak = any case _ of
  JsBreak -> true
  JsIf _ t f -> hasUnlabeledBreak t || hasUnlabeledBreak f
  JsLabeled _ b -> hasUnlabeledBreak b
  _ -> false
