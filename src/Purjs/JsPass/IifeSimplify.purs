-- | IIFE simplification and block flattening:
-- | 1. Expression IIFEs `(() => { if (c) return a; return b; })()` -> `c ? a : b`
-- |    and `(() => { return e; })()` -> `e`.
-- | 2. Statement-position IIFEs (`return (() => { ... })()`, `(() => { ... })()`,
-- |    `const x = (() => { ... return e; })()`) flattened directly into the
-- |    enclosing block when declaration names do not collide.
module Purjs.JsPass.IifeSimplify
  ( run
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst (JsExpr(..), JsIdent, JsStmt(..))
import Purjs.JsPass.AstUtil
  ( declaredInStmts
  , endsWithControlTransfer
  , hasReturnInStmts
  , isPureExpr
  , mapBlocksBottomUp
  , mapExprsBottomUp
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

run :: Array JsStmt -> Array JsStmt
run = mapExprsBottomUp simplifyIifeExpr <<< mapBlocksBottomUp false flattenBlock

simplifyIifeExpr :: JsExpr -> JsExpr
simplifyIifeExpr = case _ of
  JsCall (JsArrow [] body) [] ->
    case stmtsToExpr body of
      Just e -> e
      Nothing -> JsCall (JsArrow [] body) []
  other -> other

stmtsToExpr :: Array JsStmt -> Maybe JsExpr
stmtsToExpr stmts = case Array.uncons stmts of
  Just { head: JsReturn (Just e), tail: [] } -> Just e
  Just { head: JsIf cond [ JsReturn (Just t) ] [ JsReturn (Just f) ], tail: [] } ->
    Just (JsTernary cond t f)
  Just { head: JsIf cond [ JsReturn (Just t) ] [], tail } -> do
    f <- stmtsToExpr tail
    Just (JsTernary cond t f)
  _ -> Nothing

flattenBlock :: Array JsStmt -> Array JsStmt
flattenBlock stmts =
  let
    initDecls = declaredInStmts stmts
    res = foldl step { decls: initDecls, out: [] } stmts
  in
    res.out
  where
  step acc stmt = case stmt of
    JsReturn (Just (JsCall (JsArrow [] body) [])) ->
      let
        innerDecls = declaredInStmts body
      in
        if Set.isEmpty (Set.intersection acc.decls innerDecls) then
          { decls: Set.union acc.decls innerDecls, out: acc.out <> body }
        else
          acc { out = Array.snoc acc.out stmt }
    JsExprStmt (JsAssign lhs@(JsVar (Qualified Nothing lhsId)) (JsCall (JsArrow [] body) [])) ->
      case rewriteReturnsToAssign lhs body of
        Just rewritten ->
          let
            innerDecls = declaredInStmts rewritten
            allDecls = allDeclaredInStmts rewritten
          in
            if
              Set.isEmpty (Set.intersection acc.decls innerDecls)
                && not (Set.member lhsId allDecls) then
              { decls: Set.union acc.decls innerDecls, out: acc.out <> rewritten }
            else
              acc { out = Array.snoc acc.out stmt }
        Nothing ->
          acc { out = Array.snoc acc.out stmt }
    JsExprStmt (JsCall (JsArrow [] body) []) ->
      let
        innerDecls = declaredInStmts body
      in
        case stripVoidReturn body of
          Just stripped | Set.isEmpty (Set.intersection acc.decls innerDecls) ->
            { decls: Set.union acc.decls innerDecls, out: acc.out <> stripped }
          _ ->
            acc { out = Array.snoc acc.out stmt }
    JsConst bs
      | [ Tuple id (JsCall (JsArrow [] body) []) ] <- NonEmptyArray.toArray bs
      , Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
      , not (hasReturnInStmts init) ->
          let
            innerDecls = declaredInStmts init
          in
            if Set.isEmpty (Set.intersection acc.decls innerDecls) then
              { decls: Set.union acc.decls innerDecls
              , out: acc.out <> init <> [ JsConst (NonEmptyArray.singleton (Tuple id retExpr)) ]
              }
            else
              acc { out = Array.snoc acc.out stmt }
    _ ->
      acc { out = Array.snoc acc.out stmt }

-- | Strip an optional trailing return from a statement-position IIFE body if
-- | there are no early returns anywhere before the final statement.
stripVoidReturn :: Array JsStmt -> Maybe (Array JsStmt)
stripVoidReturn body = case Array.unsnoc body of
  Nothing -> Just []
  Just { init, last } ->
    if hasReturnInStmts init then Nothing
    else case last of
      JsReturn Nothing -> Just init
      JsReturn (Just JsUndefined) -> Just init
      JsReturn (Just e) ->
        if isPureExpr e then Just init
        else Just (Array.snoc init (JsExprStmt e))
      _ ->
        if hasReturnInStmts [ last ] then Nothing
        else Just body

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

allDeclaredInStmts :: Array JsStmt -> Set JsIdent
allDeclaredInStmts = foldl step Set.empty
  where
  step acc = case _ of
    JsConst bs -> foldl (\s (Tuple id _) -> Set.insert id s) acc bs
    JsLet bs -> foldl (\s (Tuple id _) -> Set.insert id s) acc bs
    JsIf _ t f -> Set.union acc (Set.union (allDeclaredInStmts t) (allDeclaredInStmts f))
    JsWhile _ b -> Set.union acc (allDeclaredInStmts b)
    JsFor r -> Set.union acc (Set.insert r.initIdent (allDeclaredInStmts r.body))
    JsForIn r -> Set.union acc (Set.insert r.keyIdent (allDeclaredInStmts r.body))
    _ -> acc
