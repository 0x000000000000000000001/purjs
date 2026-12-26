-- | Structured multi-return IIFE flattening helpers for `Purjs.JsPass.IifeSimplify`.
module Purjs.JsPass.IifeSimplify.MultiReturn
  ( rewriteReturnsToAssign
  , canFlattenConstMultiReturn
  , flattenWhileCondIife
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsExpr(..)
  , JsIdent
  , JsStmt(..)
  , JsUnaryOp(..)
  , identToString
  )
import Purjs.JsPass.AstUtil
  ( declaredInStmts
  , endsWithControlTransfer
  , hasReturnInStmts
  , localRefsInStmts
  )
import Purjs.JsPass.Scope
  ( allBoundInStmts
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
flattenWhileCondIife :: Set JsIdent -> Array JsStmt -> Array JsStmt -> Maybe JsStmt
flattenWhileCondIife outerUsed condBody loopBody = do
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
