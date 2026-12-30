-- | Two-branch and single-guard `Either` tag-dispatch rewriters for
-- | `Purjs.JsPass.EitherUnbox.Rewrite`.
module Purjs.JsPass.EitherUnbox.Dispatch
  ( DispatchCallbacks
  , tryMatchSingleLeftGuard
  , tryMatchTwoBranchDispatch
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Map (Map)
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst (JsExpr(..), JsIdent, JsStmt(..), JsUnaryOp(..))
import Purjs.JsPass.AstUtil
  ( countLocalRefsStmts
  , declaredInStmts
  , endsWithControlTransfer
  , localRefsInStmts
  )
import Purjs.JsPass.EitherUnbox.Flatten (tryFlattenUnboxedIife)
import Purjs.JsPass.EitherUnbox.Uses
  ( EitherTag(..)
  , matchEitherTagCheck
  , mkIsLeft
  , rewriteUnboxedUses
  , safeUnboxedUses
  )
import Purjs.JsPass.Scope (disjointRenderedNames)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type DispatchCallbacks =
  { inUnboxedFn :: Boolean
  , scopeParams :: Set JsIdent
  , rwSame :: Map JsIdent EitherTag -> Array JsStmt -> Array JsStmt
  , rwChild :: Map JsIdent EitherTag -> Array JsStmt -> Array JsStmt
  }

matchTagIf :: JsIdent -> JsStmt -> Maybe (Tuple EitherTag (Array JsStmt))
matchTagIf xId = case _ of
  JsIf c body [] | Just tag <- matchEitherTagCheck xId c -> Just (Tuple tag body)
  _ -> Nothing

tryMatchTwoBranchDispatch
  :: DispatchCallbacks
  -> Map JsIdent EitherTag
  -> JsIdent
  -> JsExpr
  -> Array JsStmt
  -> Int
  -> Maybe { nextIx :: Int, emitted :: Array JsStmt }
tryMatchTwoBranchDispatch cb knownTags xId callExpr stmts ix = do
  s1 <- Array.index stmts (ix + 1)
  Tuple t1 b1 <- matchTagIf xId s1
  s2 <- Array.index stmts (ix + 2)
  Tuple t2 b2 <- matchTagIf xId s2
  if t1 == t2 then Nothing
  else do
    let
      restStart = ix + 3
      hasFail = case Array.index stmts restStart of
        Just (JsExprStmt (JsRuntimeCall "fail" [])) -> true
        _ -> false
      afterIdx = if hasFail then restStart + 1 else restStart
      afterStmts = Array.drop afterIdx stmts
    if countLocalRefsStmts xId afterStmts > 0 then Nothing
    else if not (endsWithControlTransfer b1 && endsWithControlTransfer b2) then Nothing
    else if
      not (safeUnboxedUses cb.inUnboxedFn xId t1 b1 && safeUnboxedUses cb.inUnboxedFn xId t2 b2) then
      Nothing
    else
      let
        b1' = cb.rwChild knownTags (rewriteUnboxedUses cb.inUnboxedFn xId t1 b1)
        b2' = cb.rwChild knownTags (rewriteUnboxedUses cb.inUnboxedFn xId t2 b2)
        guard1 =
          if t1 == TagLeft then mkIsLeft (JsVar (Qualified Nothing xId))
          else JsUnary JsNot (mkIsLeft (JsVar (Qualified Nothing xId)))
        bindStmt = JsConst (NonEmptyArray.singleton (Tuple xId callExpr))
        beforeStmts = Array.take ix stmts
        outerScopeNames = Set.unions
          [ cb.scopeParams
          , declaredInStmts beforeStmts
          , Set.singleton xId
          , declaredInStmts afterStmts
          , localRefsInStmts afterStmts
          ]
        canSpliceB2 = disjointRenderedNames (declaredInStmts b2') outerScopeNames
        flattenOuterNames = Set.unions
          [ outerScopeNames, declaredInStmts b2', localRefsInStmts b2' ]
        dispatchStmts =
          if canSpliceB2 then Array.cons (JsIf guard1 b1' []) b2'
          else [ JsIf guard1 b1' b2' ]
      in
        case
          if cb.inUnboxedFn && t1 == TagLeft && canSpliceB2 then
            tryFlattenUnboxedIife xId callExpr b1' b2' flattenOuterNames
          else Nothing
          of
          Just flat -> Just { nextIx: afterIdx, emitted: flat }
          Nothing -> Just { nextIx: afterIdx, emitted: Array.cons bindStmt dispatchStmts }

tryMatchSingleLeftGuard
  :: DispatchCallbacks
  -> Map JsIdent EitherTag
  -> JsIdent
  -> JsExpr
  -> Array JsStmt
  -> Int
  -> Maybe { nextIx :: Int, emitted :: Array JsStmt }
tryMatchSingleLeftGuard cb knownTags xId callExpr stmts ix = do
  let rest = Array.drop (ix + 1) stmts
  { head: s1, tail } <- Array.uncons rest
  Tuple t1 b1 <- matchTagIf xId s1
  if not (endsWithControlTransfer b1) then Nothing
  else
    let
      t2 = if t1 == TagLeft then TagRight else TagLeft
    in
      if
        not
          (safeUnboxedUses cb.inUnboxedFn xId t1 b1 && safeUnboxedUses cb.inUnboxedFn xId t2 tail) then
        Nothing
      else
        let
          b1' = cb.rwChild knownTags (rewriteUnboxedUses cb.inUnboxedFn xId t1 b1)
          tail' = cb.rwSame knownTags (rewriteUnboxedUses cb.inUnboxedFn xId t2 tail)
          guard1 =
            if t1 == TagLeft then mkIsLeft (JsVar (Qualified Nothing xId))
            else JsUnary JsNot (mkIsLeft (JsVar (Qualified Nothing xId)))
          bindStmt = JsConst (NonEmptyArray.singleton (Tuple xId callExpr))
          beforeStmts = Array.take ix stmts
          flattenOuterNames = Set.unions
            [ cb.scopeParams
            , declaredInStmts beforeStmts
            , Set.singleton xId
            , declaredInStmts tail'
            , localRefsInStmts tail'
            ]
        in
          case
            if cb.inUnboxedFn && t1 == TagLeft then
              tryFlattenUnboxedIife xId callExpr b1' tail' flattenOuterNames
            else Nothing
            of
            Just flat -> Just { nextIx: Array.length stmts, emitted: flat }
            Nothing ->
              Just
                { nextIx: Array.length stmts, emitted: [ bindStmt, JsIf guard1 b1' [] ] <> tail' }
