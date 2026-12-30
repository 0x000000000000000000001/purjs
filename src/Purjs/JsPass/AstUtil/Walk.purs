-- | Shared AST substitution and bottom-up block/expression traversal helpers
-- | re-exported by `Purjs.JsPass.AstUtil`.
module Purjs.JsPass.AstUtil.Walk
  ( declaredInStmts
  , hasReturnInStmts
  , hasUnlabeledBreak
  , endsWithControlTransfer
  , cannotFallThrough
  , substExpr
  , substStmts
  , mapBlocksBottomUp
  , mapBlocksBottomUpWithParams
  , mapExprsBottomUp
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all, any, foldl)
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..), fst)
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

-- | Top-level `const`/`let` names declared directly in a statement list.
declaredInStmts :: Array JsStmt -> Set JsIdent
declaredInStmts = foldl step Set.empty
  where
  step acc = case _ of
    JsConst bs -> foldl (\s (Tuple id _) -> Set.insert id s) acc bs
    JsLet bs -> foldl (\s (Tuple id _) -> Set.insert id s) acc bs
    _ -> acc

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

substStmts :: JsIdent -> JsExpr -> Array JsStmt -> Array JsStmt
substStmts target replacement stmts =
  if Set.member target (declaredInStmts stmts) then stmts
  else map substStmt stmts
  where
  substStmt = case _ of
    JsConst bs ->
      JsConst (map (\(Tuple id e) -> Tuple id (substExpr target replacement e)) bs)
    JsLet bs ->
      JsLet (map (\(Tuple id mb) -> Tuple id (map (substExpr target replacement) mb)) bs)
    JsExprStmt e ->
      JsExprStmt (substExpr target replacement e)
    JsReturn mb ->
      JsReturn (map (substExpr target replacement) mb)
    JsIf c t f ->
      JsIf (substExpr target replacement c)
        (substStmts target replacement t)
        (substStmts target replacement f)
    JsWhile c b ->
      JsWhile (substExpr target replacement c) (substStmts target replacement b)
    JsFor r ->
      let
        initE' = substExpr target replacement r.initExpr
        endId' = map (\(Tuple id e) -> Tuple id (substExpr target replacement e)) r.endIdent
        shadowed = r.initIdent == target || (map fst r.endIdent == Just target)
      in
        if shadowed then JsFor r { initExpr = initE', endIdent = endId' }
        else JsFor r
          { initExpr = initE'
          , endIdent = endId'
          , cond = substExpr target replacement r.cond
          , step = substExpr target replacement r.step
          , body = substStmts target replacement r.body
          }
    JsForIn r ->
      let
        objE' = substExpr target replacement r.objExpr
        body' = if r.keyIdent == target then r.body else substStmts target replacement r.body
      in
        JsForIn r { objExpr = objE', body = body' }
    JsLabeled l b -> JsLabeled l (substStmts target replacement b)
    JsSwitch scrut cases def ->
      JsSwitch (substExpr target replacement scrut)
        ( map
            ( \(Tuple k b) -> Tuple (substExpr target replacement k)
                (substStmts target replacement b)
            )
            cases
        )
        (substStmts target replacement def)
    other -> other

substExpr :: JsIdent -> JsExpr -> JsExpr -> JsExpr
substExpr target replacement = go
  where
  go = case _ of
    JsVar (Qualified Nothing id) | id == target -> replacement
    JsRuntimeCall h args -> JsRuntimeCall h (map go args)
    JsIntrinsic op args -> JsIntrinsic op (map go args)
    JsArray elems -> JsArray (map goArr elems)
    JsObject elems -> JsObject (map goObj elems)
    JsProp e p -> JsProp (go e) p
    JsIndex a b -> JsIndex (go a) (go b)
    JsCall fn args -> JsCall (go fn) (map goArr args)
    JsNew fn args -> JsNew (go fn) (map goArr args)
    JsArrow params body ->
      if Array.elem target params then JsArrow params body
      else JsArrow params (substStmts target replacement body)
    JsUnary op e -> JsUnary op (go e)
    JsBinary op a b -> JsBinary op (go a) (go b)
    JsTernary c t f -> JsTernary (go c) (go t) (go f)
    JsAssign a b -> JsAssign (go a) (go b)
    JsSeq es -> JsSeq (map go es)
    JsPure e -> JsPure (go e)
    JsComment l e -> JsComment l (go e)
    other -> other

  goArr = case _ of
    JsArrayVal e -> JsArrayVal (go e)
    JsArraySpread e -> JsArraySpread (go e)

  goObj = case _ of
    JsObjProp k e -> JsObjProp k (go e)
    JsObjSpread e -> JsObjSpread (go e)

-- | Apply a statement-block rewrite bottom-up across all nested function bodies
-- | and control-flow blocks (does NOT apply `f` to the top-level module list
-- | itself unless requested via `applyTopLevel`).
mapBlocksBottomUp :: Boolean -> (Array JsStmt -> Array JsStmt) -> Array JsStmt -> Array JsStmt
mapBlocksBottomUp applyTopLevel f = mapBlocksBottomUpWithParams applyTopLevel (\_ -> f)

-- | Like `mapBlocksBottomUp`, passing the lexical parameter set of the
-- | immediately enclosing `JsArrow` (or `Set.empty` for control-flow blocks).
mapBlocksBottomUpWithParams
  :: Boolean -> (Set JsIdent -> Array JsStmt -> Array JsStmt) -> Array JsStmt -> Array JsStmt
mapBlocksBottomUpWithParams applyTopLevel f stmts =
  let
    descended = map descendStmt stmts
  in
    if applyTopLevel then f Set.empty descended else descended
  where
  descendBlock scopeParams bs = f scopeParams (map descendStmt bs)

  descendStmt = case _ of
    JsConst bs -> JsConst (map (\(Tuple id e) -> Tuple id (descendExpr e)) bs)
    JsLet bs -> JsLet (map (\(Tuple id mb) -> Tuple id (map descendExpr mb)) bs)
    JsExprStmt e -> JsExprStmt (descendExpr e)
    JsReturn mb -> JsReturn (map descendExpr mb)
    JsIf c t el -> JsIf (descendExpr c) (descendBlock Set.empty t) (descendBlock Set.empty el)
    JsWhile c b -> JsWhile (descendExpr c) (descendBlock Set.empty b)
    JsFor r -> JsFor r
      { initExpr = descendExpr r.initExpr
      , endIdent = map (\(Tuple id e) -> Tuple id (descendExpr e)) r.endIdent
      , cond = descendExpr r.cond
      , step = descendExpr r.step
      , body = descendBlock Set.empty r.body
      }
    JsForIn r -> JsForIn r { objExpr = descendExpr r.objExpr, body = descendBlock Set.empty r.body }
    JsLabeled l b -> JsLabeled l (descendBlock Set.empty b)
    JsSwitch scrut cases def ->
      JsSwitch (descendExpr scrut)
        (map (\(Tuple k b) -> Tuple (descendExpr k) (descendBlock Set.empty b)) cases)
        (descendBlock Set.empty def)
    other -> other

  descendExpr = case _ of
    JsRuntimeCall h args -> JsRuntimeCall h (map descendExpr args)
    JsIntrinsic op args -> JsIntrinsic op (map descendExpr args)
    JsArray elems -> JsArray (map descendArr elems)
    JsObject elems -> JsObject (map descendObj elems)
    JsProp e p -> JsProp (descendExpr e) p
    JsIndex a b -> JsIndex (descendExpr a) (descendExpr b)
    JsCall fn args -> JsCall (descendExpr fn) (map descendArr args)
    JsNew fn args -> JsNew (descendExpr fn) (map descendArr args)
    JsArrow params body -> JsArrow params (descendBlock (Set.fromFoldable params) body)
    JsUnary op e -> JsUnary op (descendExpr e)
    JsBinary op a b -> JsBinary op (descendExpr a) (descendExpr b)
    JsTernary c t el -> JsTernary (descendExpr c) (descendExpr t) (descendExpr el)
    JsAssign a b -> JsAssign (descendExpr a) (descendExpr b)
    JsSeq es -> JsSeq (map descendExpr es)
    JsPure e -> JsPure (descendExpr e)
    JsComment l e -> JsComment l (descendExpr e)
    other -> other

  descendArr = case _ of
    JsArrayVal e -> JsArrayVal (descendExpr e)
    JsArraySpread e -> JsArraySpread (descendExpr e)

  descendObj = case _ of
    JsObjProp k e -> JsObjProp k (descendExpr e)
    JsObjSpread e -> JsObjSpread (descendExpr e)

-- | Apply an expression rewrite bottom-up across all statements and sub-expressions.
mapExprsBottomUp :: (JsExpr -> JsExpr) -> Array JsStmt -> Array JsStmt
mapExprsBottomUp f = map goStmt
  where
  goStmt = case _ of
    JsConst bs -> JsConst (map (\(Tuple id e) -> Tuple id (goExpr e)) bs)
    JsLet bs -> JsLet (map (\(Tuple id mb) -> Tuple id (map goExpr mb)) bs)
    JsExprStmt e -> JsExprStmt (goExpr e)
    JsReturn mb -> JsReturn (map goExpr mb)
    JsIf c t el -> JsIf (goExpr c) (map goStmt t) (map goStmt el)
    JsWhile c b -> JsWhile (goExpr c) (map goStmt b)
    JsFor r -> JsFor r
      { initExpr = goExpr r.initExpr
      , endIdent = map (\(Tuple id e) -> Tuple id (goExpr e)) r.endIdent
      , cond = goExpr r.cond
      , step = goExpr r.step
      , body = map goStmt r.body
      }
    JsForIn r -> JsForIn r { objExpr = goExpr r.objExpr, body = map goStmt r.body }
    JsLabeled l b -> JsLabeled l (map goStmt b)
    JsSwitch scrut cases def ->
      JsSwitch (goExpr scrut)
        (map (\(Tuple k b) -> Tuple (goExpr k) (map goStmt b)) cases)
        (map goStmt def)
    other -> other

  goExpr expr = f case expr of
    JsRuntimeCall h args -> JsRuntimeCall h (map goExpr args)
    JsIntrinsic op args -> JsIntrinsic op (map goExpr args)
    JsArray elems -> JsArray (map goArr elems)
    JsObject elems -> JsObject (map goObj elems)
    JsProp e p -> JsProp (goExpr e) p
    JsIndex a b -> JsIndex (goExpr a) (goExpr b)
    JsCall fn args -> JsCall (goExpr fn) (map goArr args)
    JsNew fn args -> JsNew (goExpr fn) (map goArr args)
    JsArrow params body -> JsArrow params (map goStmt body)
    JsUnary op e -> JsUnary op (goExpr e)
    JsBinary op a b -> JsBinary op (goExpr a) (goExpr b)
    JsTernary c t el -> JsTernary (goExpr c) (goExpr t) (goExpr el)
    JsAssign a b -> JsAssign (goExpr a) (goExpr b)
    JsSeq es -> JsSeq (map goExpr es)
    JsPure e -> JsPure (goExpr e)
    JsComment l e -> JsComment l (goExpr e)
    other -> other

  goArr = case _ of
    JsArrayVal e -> JsArrayVal (goExpr e)
    JsArraySpread e -> JsArraySpread (goExpr e)

  goObj = case _ of
    JsObjProp k e -> JsObjProp k (goExpr e)
    JsObjSpread e -> JsObjSpread (goExpr e)
