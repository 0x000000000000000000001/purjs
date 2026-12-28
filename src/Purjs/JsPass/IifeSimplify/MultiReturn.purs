-- | Structured multi-return IIFE flattening helpers for `Purjs.JsPass.IifeSimplify`.
module Purjs.JsPass.IifeSimplify.MultiReturn
  ( rewriteReturnsToAssign
  , canFlattenConstMultiReturn
  , flattenWhileCondIife
  , stripVoidReturn
  , canInlineConstInExpr
  , stmtsToExpr
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent
  , JsStmt(..)
  , JsUnaryOp(..)
  , identToString
  )
import Purjs.JsPass.AstUtil
  ( countLocalRefsExpr
  , countLocalRefsStmts
  , declaredInStmts
  , endsWithControlTransfer
  , hasReturnInStmts
  , isPureExpr
  , isSimpleAtom
  , localRefsInExpr
  , localRefsInStmts
  , substExpr
  )
import Purjs.JsPass.Scope
  ( allBoundInExpr
  , allBoundInStmts
  , allDeclaredInStmts
  , pickFresh
  , renameCollidingDecls
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

-- | True when declaring `let id;` before flattening `body` cannot capture or
-- | collide with any rendered identifier bound or referenced inside `body`.
canFlattenConstMultiReturn :: JsIdent -> Array JsStmt -> Boolean
canFlattenConstMultiReturn id body =
  let
    idStr = identToString id
    bodyNames = Set.map identToString (Set.union (allBoundInStmts body) (localRefsInStmts body))
  in
    not (Set.member idStr bodyNames)

-- | Rewrite structured tail returns in an IIFE body into assignments `lhs = expr`.
-- | Early `if (c) { ... return a; }` followed by `tail` is rewritten into
-- | `if (c) { ... lhs = a; } else { <tail> }` only when the `then` branch
-- | terminates unconditionally, preserving exact control flow.
rewriteReturnsToAssign :: JsExpr -> Array JsStmt -> Maybe (Array JsStmt)
rewriteReturnsToAssign lhs stmts = case Array.uncons stmts of
  Nothing -> Nothing
  Just { head, tail } -> case head of
    JsReturn (Just e) | Array.null tail ->
      Just [ JsExprStmt (JsAssign lhs e) ]
    JsExprStmt (JsRuntimeCall "fail" []) | Array.null tail ->
      Just [ head ]
    JsIf c t f
      | Array.null f && not (Array.null tail) && endsWithControlTransfer t -> do
          t' <- rewriteReturnsToAssign lhs t
          tail' <- rewriteReturnsToAssign lhs tail
          Just [ JsIf c t' tail' ]
      | not (Array.null f) && Array.null tail -> do
          t' <- rewriteReturnsToAssign lhs t
          f' <- rewriteReturnsToAssign lhs f
          Just [ JsIf c t' f' ]
      | not (hasReturnInStmts [ head ]) -> do
          tail' <- rewriteReturnsToAssign lhs tail
          Just (Array.cons head tail')
      | otherwise -> Nothing
    _
      | not (hasReturnInStmts [ head ]) && not (Array.null tail) -> do
          tail' <- rewriteReturnsToAssign lhs tail
          Just (Array.cons head tail')
      | otherwise -> Nothing

-- | Lower `while ((() => { <condBody> })()) { <loopBody> }` into
-- | `while (true) { let $c; <rewritten condBody>; if (!$c) { break; } <loopBody> }`.
-- | When `<loopBody>` is empty and `<condBody>` returns only boolean literals
-- | with no nested loops, emit `continue` / `break` directly without `$wcond`.
flattenWhileCondIife :: Set JsIdent -> Array JsStmt -> Array JsStmt -> Maybe JsStmt
flattenWhileCondIife outerUsed condBody loopBody
  | Array.null loopBody
  , Just direct <- rewriteEmptyBodyCond condBody =
      Just (JsWhile (JsBool true) direct)
  | otherwise = do
      let
        loopDecls = declaredInStmts loopBody
        loopRefs = localRefsInStmts loopBody
        usedAll = Set.unions
          [ outerUsed
          , loopDecls
          , allDeclaredInStmts loopBody
          , loopRefs
          , allBoundInStmts condBody
          , localRefsInStmts condBody
          ]
        condId = pickFresh usedAll "$wcond"
      rewritten <- rewriteReturnsToAssign (JsVar (Qualified Nothing condId)) condBody
      let
        forbidden = Set.unions [ Set.singleton condId, loopDecls, loopRefs ]
        renamed = renameCollidingDecls forbidden (Set.insert condId usedAll) rewritten
        letStmt = JsLet (NonEmptyArray.singleton (Tuple condId Nothing))
        breakStmt = JsIf (JsUnary JsNot (JsVar (Qualified Nothing condId))) [ JsBreak ] []
      Just (JsWhile (JsBool true) ([ letStmt ] <> renamed <> [ breakStmt ] <> loopBody))

rewriteEmptyBodyCond :: Array JsStmt -> Maybe (Array JsStmt)
rewriteEmptyBodyCond stmts = case Array.uncons stmts of
  Nothing -> Nothing
  Just { head, tail } -> case head of
    JsReturn (Just (JsBool true)) | Array.null tail -> Just [ JsContinue ]
    JsReturn (Just (JsBool false)) | Array.null tail -> Just [ JsBreak ]
    JsExprStmt (JsRuntimeCall "fail" []) | Array.null tail -> Just [ head ]
    JsIf c t f
      | Array.null f && not (Array.null tail) && endsWithControlTransfer t -> do
          t' <- rewriteEmptyBodyCond t
          tail' <- rewriteEmptyBodyCond tail
          Just [ JsIf c t' tail' ]
      | not (Array.null f) && Array.null tail -> do
          t' <- rewriteEmptyBodyCond t
          f' <- rewriteEmptyBodyCond f
          Just [ JsIf c t' f' ]
      | not (hasReturnInStmts [ head ]) ->
          Array.cons head <$> rewriteEmptyBodyCond tail
      | otherwise -> Nothing
    _
      | not (hasReturnInStmts [ head ]) && not (Array.null tail) ->
          Array.cons head <$> rewriteEmptyBodyCond tail
      | otherwise -> Nothing

-- | Strip void returns from a statement-position IIFE body, including
-- | structured early `if (c) { ...; return undefined; }` guards.
stripVoidReturn :: Array JsStmt -> Maybe (Array JsStmt)
stripVoidReturn body = case Array.unsnoc body of
  Nothing -> Just []
  Just { init, last: JsReturn Nothing } | not (hasReturnInStmts init) -> Just init
  Just { init, last: JsReturn (Just JsUndefined) } | not (hasReturnInStmts init) -> Just init
  Just { init, last: JsReturn (Just e) } | not (hasReturnInStmts init) ->
    Just (if isPureExpr e then init else Array.snoc init (JsExprStmt e))
  _ | not (hasReturnInStmts body) -> Just body
  _ -> stripStructuredVoid body

stripStructuredVoid :: Array JsStmt -> Maybe (Array JsStmt)
stripStructuredVoid stmts = case Array.uncons stmts of
  Nothing -> Just []
  Just { head, tail } -> case head of
    JsReturn Nothing | Array.null tail -> Just []
    JsReturn (Just JsUndefined) | Array.null tail -> Just []
    JsReturn (Just e) | Array.null tail ->
      Just (if isPureExpr e then [] else [ JsExprStmt e ])
    JsExprStmt (JsRuntimeCall "fail" []) | Array.null tail -> Just [ head ]
    JsIf c t f
      | Array.null f && endsWithControlTransfer t -> do
          t' <- stripStructuredVoid t
          tail' <- stripStructuredVoid tail
          Just [ JsIf c t' tail' ]
      | not (Array.null f) && Array.null tail -> do
          t' <- stripStructuredVoid t
          f' <- stripStructuredVoid f
          Just [ JsIf c t' f' ]
      | not (hasReturnInStmts [ head ]) -> Array.cons head <$> stripStructuredVoid tail
      | otherwise -> Nothing
    _
      | not (hasReturnInStmts [ head ]) -> Array.cons head <$> stripStructuredVoid tail
      | otherwise -> Nothing

canInlineConstInExpr :: JsIdent -> JsExpr -> Array JsStmt -> Boolean
canInlineConstInExpr id rhs tail
  | isSimpleAtom rhs = true
  | countLocalRefsStmts id tail == 1 && isPureExpr rhs = true
  | isCheapTotalArith rhs && countLocalRefsStmts id tail <= 2 = true
  | [ JsReturn (Just retExpr) ] <- tail
  , isSimplePropChain rhs
  , countLocalRefsExpr id retExpr >= 1
  , isPureExpr retExpr = true
  | otherwise = false

isCheapTotalArith :: JsExpr -> Boolean
isCheapTotalArith = go 0
  where
  go depth e
    | depth > 2 = false
    | otherwise = case e of
        JsVar _ -> true
        JsInt _ -> true
        JsBool _ -> true
        JsUnary op a -> op /= JsDelete && go (depth + 1) a
        JsBinary op a b ->
          op /= JsInstanceOf && go (depth + 1) a && go (depth + 1) b
        _ -> false

isSimplePropChain :: JsExpr -> Boolean
isSimplePropChain = case _ of
  JsProp (JsVar (Qualified Nothing _)) _ -> true
  JsProp (JsProp (JsVar (Qualified Nothing _)) _) _ -> true
  _ -> false

stmtsToExpr :: Array JsStmt -> Maybe JsExpr
stmtsToExpr stmts = case Array.uncons stmts of
  Just { head: JsReturn (Just e), tail: [] } -> Just e
  Just { head: JsExprStmt (JsRuntimeCall "fail" []), tail: [] } ->
    Just (JsRuntimeCall "fail" [])
  Just { head: JsConst bs, tail }
    | [ Tuple id rhs ] <- NonEmptyArray.toArray bs
    , rhsRefs <- localRefsInExpr rhs
    , not (Set.member id rhsRefs)
    , Set.isEmpty (Set.intersection rhsRefs (declaredInStmts tail))
    , canInlineConstInExpr id rhs tail -> do
        inner <- stmtsToExpr tail
        if Set.isEmpty (Set.intersection rhsRefs (allBoundInExpr inner)) then
          Just (substExpr id rhs inner)
        else Nothing
  Just { head: JsIf (JsBool true) t _, tail: [] } -> stmtsToExpr t
  Just { head: JsIf (JsBool true) t _, tail }
    | Array.null t -> stmtsToExpr tail
    | otherwise -> stmtsToExpr t
  Just { head: JsIf (JsBool false) _ [], tail } -> stmtsToExpr tail
  Just { head: JsIf (JsBool false) _ f, tail: [] } -> stmtsToExpr f
  Just { head: JsIf cond t f, tail: [] } | not (Array.null f) -> do
    tExpr <- stmtsToExpr t
    fExpr <- stmtsToExpr f
    Just (JsTernary cond tExpr fExpr)
  Just { head: JsIf cond t [], tail } -> do
    tExpr <- stmtsToExpr t
    fExpr <- stmtsToExpr tail
    Just (JsTernary cond tExpr fExpr)
  _ -> Nothing
