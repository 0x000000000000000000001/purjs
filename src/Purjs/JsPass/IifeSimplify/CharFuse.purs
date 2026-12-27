-- | Generalized `charAt` + `toCharCode` fusion for
-- | `Purjs.JsPass.IifeSimplify`:
-- | 1. Fuses verified `const t = s.charAt(i)` with a single `t.charCodeAt(0)`
-- |    in the immediately following statement when `t` is dead afterward and
-- |    `s`/`i` are immutable pure expressions.
-- | 2. When every occurrence of `t` in the remaining block is `t.charCodeAt(0)`
-- |    (with no shadowing), rewrites `const t = s.charCodeAt(i)` in place and
-- |    replaces all `t.charCodeAt(0)` with `t`.
module Purjs.JsPass.IifeSimplify.CharFuse
  ( fuseAdjacentCharCodeAt
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent
  , JsIntrinsicOp(..)
  , JsStmt(..)
  )
import Purjs.JsPass.AstUtil
  ( countLocalRefsExpr
  , countLocalRefsStmts
  , declaredInStmts
  , isImmutablePureExpr
  , isPureExpr
  , localRefsInExpr
  , mapExprsBottomUp
  )
import Purjs.JsPass.Scope (allBoundInStmts, allDeclaredInStmts)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

fuseAdjacentCharCodeAt :: Set JsIdent -> Array JsStmt -> Array JsStmt
fuseAdjacentCharCodeAt mutated = go 0 []
  where
  go ix acc stmts
    | ix >= Array.length stmts = acc
    | otherwise = case tryFuseAdjacent mutated stmts ix of
        Just fused -> go (ix + 2) (Array.snoc acc fused) stmts
        Nothing -> case tryFuseWholeBlock stmts ix of
          Just (Tuple decl' rest') ->
            go 0 (Array.snoc acc decl') rest'
          Nothing -> case Array.index stmts ix of
            Just s -> go (ix + 1) (Array.snoc acc s) stmts
            Nothing -> acc

tryFuseAdjacent :: Set JsIdent -> Array JsStmt -> Int -> Maybe JsStmt
tryFuseAdjacent mutated stmts ix = case Array.index stmts ix of
  Just (JsConst bs1)
    | [ Tuple tmpId (JsIntrinsic JsStrCharAt [ s, idx ]) ] <- NonEmptyArray.toArray bs1
    , isImmutablePureExpr mutated s && isImmutablePureExpr mutated idx
    , countLocalRefsStmts tmpId (Array.drop (ix + 2) stmts) == 0 -> do
        stmtNext <- Array.index stmts (ix + 1)
        let
          refs = Set.union (localRefsInExpr s) (localRefsInExpr idx)
          nextDecls = declaredInStmts [ stmtNext ]
        if
          countLocalRefsStmts tmpId [ stmtNext ] /= 1
            || Set.member tmpId nextDecls
            || not (Set.isEmpty (Set.intersection refs nextDecls))
            || not (Set.isEmpty (Set.intersection refs (allDeclaredInStmts [ stmtNext ]))) then
          Nothing
        else
          replaceCharCodeInStmt tmpId (JsIntrinsic JsStrCharCodeAt [ s, idx ]) stmtNext
  _ -> Nothing

tryFuseWholeBlock :: Array JsStmt -> Int -> Maybe (Tuple JsStmt (Array JsStmt))
tryFuseWholeBlock stmts ix = case Array.index stmts ix of
  Just (JsConst bs1)
    | [ Tuple tmpId (JsIntrinsic JsStrCharAt [ s, idx ]) ] <- NonEmptyArray.toArray bs1 ->
        let
          rest = Array.drop (ix + 1) stmts
        in
          if
            countLocalRefsStmts tmpId rest > 0
              && not (Set.member tmpId (allBoundInStmts rest))
              && countLocalRefsStmts tmpId (mapExprsBottomUp (stripCharToCode tmpId) rest) == 0 then
            let
              decl' = JsConst
                (NonEmptyArray.singleton (Tuple tmpId (JsIntrinsic JsStrCharCodeAt [ s, idx ])))
              rest' = mapExprsBottomUp (unwrapCharToCode tmpId) rest
            in
              Just (Tuple decl' rest')
          else
            Nothing
  _ -> Nothing

stripCharToCode :: JsIdent -> JsExpr -> JsExpr
stripCharToCode tmpId = case _ of
  JsIntrinsic JsCharToCode [ JsVar (Qualified Nothing id) ] | id == tmpId -> JsUndefined
  other -> other

unwrapCharToCode :: JsIdent -> JsExpr -> JsExpr
unwrapCharToCode tmpId = case _ of
  JsIntrinsic JsCharToCode [ JsVar (Qualified Nothing id) ] | id == tmpId ->
    JsVar (Qualified Nothing tmpId)
  other -> other

replaceCharCodeInStmt :: JsIdent -> JsExpr -> JsStmt -> Maybe JsStmt
replaceCharCodeInStmt tmpId repl = case _ of
  JsConst bs | [ Tuple dst e ] <- NonEmptyArray.toArray bs ->
    JsConst <<< NonEmptyArray.singleton <<< Tuple dst <$> replaceCharCodeInExpr tmpId repl e
  JsReturn (Just e) ->
    JsReturn <<< Just <$> replaceCharCodeInExpr tmpId repl e
  JsExprStmt e ->
    JsExprStmt <$> replaceCharCodeInExpr tmpId repl e
  JsIf c t f | countLocalRefsStmts tmpId t == 0 && countLocalRefsStmts tmpId f == 0 ->
    (\c' -> JsIf c' t f) <$> replaceCharCodeInExpr tmpId repl c
  _ -> Nothing

replaceCharCodeInExpr :: JsIdent -> JsExpr -> JsExpr -> Maybe JsExpr
replaceCharCodeInExpr tmpId repl = go
  where
  go = case _ of
    JsIntrinsic JsCharToCode [ JsVar (Qualified Nothing id) ] | id == tmpId -> Just repl
    JsVar (Qualified Nothing id) | id == tmpId -> Nothing
    JsUnary op e -> JsUnary op <$> go e
    JsBinary op a b
      | countLocalRefsExpr tmpId a > 0 -> (\a' -> JsBinary op a' b) <$> go a
      | op /= JsAnd && op /= JsOr && isPureExpr a -> JsBinary op a <$> go b
      | otherwise -> Nothing
    JsTernary c t f
      | countLocalRefsExpr tmpId c > 0 -> (\c' -> JsTernary c' t f) <$> go c
      | otherwise -> Nothing
    JsCall fn args
      | countLocalRefsExpr tmpId fn == 0 ->
          JsCall fn <$> replaceInArr tmpId go args
    JsRuntimeCall h args -> JsRuntimeCall h <$> replaceInList tmpId go args
    JsIntrinsic op args -> JsIntrinsic op <$> replaceInList tmpId go args
    JsProp e p -> (\e' -> JsProp e' p) <$> go e
    JsIndex a b
      | countLocalRefsExpr tmpId a > 0 -> (\a' -> JsIndex a' b) <$> go a
      | isPureExpr a -> JsIndex a <$> go b
    JsAssign lhs@(JsVar _) rhs | countLocalRefsExpr tmpId lhs == 0 -> JsAssign lhs <$> go rhs
    JsComment l e -> JsComment l <$> go e
    _ -> Nothing

replaceInArr
  :: JsIdent -> (JsExpr -> Maybe JsExpr) -> Array JsArrayElem -> Maybe (Array JsArrayElem)
replaceInArr tmpId go elems =
  case foldl step (Just { done: false, out: [] }) elems of
    Just r | r.done -> Just r.out
    _ -> Nothing
  where
  step acc el = case acc of
    Nothing -> Nothing
    Just st ->
      let
        e = arrElemE el
      in
        if st.done then
          if countLocalRefsExpr tmpId e == 0 then Just (st { out = Array.snoc st.out el })
          else Nothing
        else if countLocalRefsExpr tmpId e > 0 then
          case el of
            JsArrayVal v ->
              map (\v' -> { done: true, out: Array.snoc st.out (JsArrayVal v') }) (go v)
            JsArraySpread _ -> Nothing
        else Just (st { out = Array.snoc st.out el })

replaceInList :: JsIdent -> (JsExpr -> Maybe JsExpr) -> Array JsExpr -> Maybe (Array JsExpr)
replaceInList tmpId go es =
  case foldl step (Just { done: false, out: [] }) es of
    Just r | r.done -> Just r.out
    _ -> Nothing
  where
  step acc e = case acc of
    Nothing -> Nothing
    Just st ->
      if st.done then
        if countLocalRefsExpr tmpId e == 0 then Just (st { out = Array.snoc st.out e })
        else Nothing
      else if countLocalRefsExpr tmpId e > 0 then
        map (\e' -> { done: true, out: Array.snoc st.out e' }) (go e)
      else Just (st { out = Array.snoc st.out e })

arrElemE :: JsArrayElem -> JsExpr
arrElemE = case _ of
  JsArrayVal e -> e
  JsArraySpread e -> e
