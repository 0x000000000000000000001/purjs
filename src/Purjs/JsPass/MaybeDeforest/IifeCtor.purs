-- | Extended constructor-case deforestation helpers for `Purjs.JsPass.MaybeDeforest`:
-- | 1. Module-level constant-tag function collection (`const f = (...) => ({ tag: K, ... })`)
-- |    enabling single-sided ternary constructor splitting without code duplication.
-- | 2. Constant-constructor folding and ternary/IIFE chaining into following IIFEs.
-- | 3. Re-exports `tryRewriteCtorIifeConsumer` from `IifeConsumer`.
module Purjs.JsPass.MaybeDeforest.IifeCtor
  ( ConstTagInfo
  , ConstTagMap
  , collectConstTagFns
  , tryRewriteConstCtorBind
  , tryRewriteConstTagTernary
  , tryRewriteIifeChain
  , module Consumer
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst (JsArrayElem(..), JsExpr(..), JsIdent, JsStmt(..))
import Purjs.JsPass.AstUtil
  ( countLocalRefsStmts
  , endsWithControlTransfer
  , isImmutablePureExpr
  , isPureExpr
  , localRefsInExpr
  , localRefsInStmt
  )
import Purjs.JsPass.MaybeDeforest.Fields
  ( CtorApp
  , extractCtorApp
  , hasTopDeclCapture
  , matchTagIf
  , negateCond
  , onlyFieldReads
  , replaceFieldReads
  )
import Purjs.JsPass.MaybeDeforest.IifeConsumer (tryRewriteCtorIifeConsumer) as Consumer
import Purjs.JsPass.Scope (allBoundInStmts)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type ConstTagInfo = { tag :: Int, isPure :: Boolean }

type ConstTagMap = Map JsIdent ConstTagInfo

type RewriteStep =
  { nextIx :: Int
  , emitted :: Array JsStmt
  }

collectConstTagFns :: Array JsStmt -> ConstTagMap
collectConstTagFns = foldl step Map.empty
  where
  step acc = case _ of
    JsConst bs | [ Tuple fnId (JsArrow _ body) ] <- NonEmptyArray.toArray bs ->
      case uniformReturnTag body of
        Just info -> Map.insert fnId info acc
        Nothing -> acc
    _ -> acc

uniformReturnTag :: Array JsStmt -> Maybe ConstTagInfo
uniformReturnTag stmts = do
  tags <- collectTags stmts
  case Array.uncons tags of
    Just { head, tail } | Array.all (_ == head) tail ->
      Just { tag: head, isPure: isPureSingleReturn stmts }
    _ -> Nothing
  where
  isPureSingleReturn = case _ of
    [ JsReturn (Just e) ] -> isPureExpr e
    _ -> false

  collectTags xs = Array.foldM stepTag [] xs

  stepTag acc = case _ of
    JsReturn (Just e) -> case extractCtorApp e of
      Just c -> Just (Array.snoc acc c.tag)
      Nothing -> Nothing
    JsReturn Nothing -> Nothing
    JsIf _ t f -> do
      ts <- collectTags t
      fs <- collectTags f
      Just (acc <> ts <> fs)
    JsWhile _ _ -> Nothing
    JsFor _ -> Nothing
    JsForIn _ -> Nothing
    _ -> Just acc

tryRewriteConstCtorBind
  :: Set JsIdent -> (Array JsStmt -> Array JsStmt) -> Array JsStmt -> Int -> Maybe RewriteStep
tryRewriteConstCtorBind mutated rewriteBlock stmts ix = do
  stmt0 <- Array.index stmts ix
  Tuple tmpId ctor <- case stmt0 of
    JsConst bs | [ Tuple id rhs ] <- NonEmptyArray.toArray bs ->
      Tuple id <$> extractCtorApp rhs
    _ -> Nothing
  stmt1 <- Array.index stmts (ix + 1)
  Tuple tag1 body1 <- matchTagIf tmpId stmt1
  if countLocalRefsStmts tmpId (Array.take ix stmts) > 0 then Nothing
  else case Array.index stmts (ix + 2) >>= matchTagIf tmpId of
    Just (Tuple tag2 body2) ->
      let
        restStart = ix + 3
        hasFail = case Array.index stmts restStart of
          Just (JsExprStmt (JsRuntimeCall "fail" [])) -> true
          _ -> false
        afterIdx = if hasFail then restStart + 1 else restStart
        restStmts = Array.drop afterIdx stmts
      in
        if
          countLocalRefsStmts tmpId restStmts > 0 || countLocalRefsStmts tmpId (Array.take ix stmts)
            > 0 then
          Nothing
        else if not (endsWithControlTransfer body1 && endsWithControlTransfer body2) && hasFail then
          Nothing
        else do
          chosen <-
            if ctor.tag == tag1 then Just body1
            else if ctor.tag == tag2 then Just body2
            else Nothing
          if not (onlyFieldReads tmpId chosen) || hasTopDeclCapture tmpId ctor.fields chosen then
            Just { nextIx: afterIdx, emitted: Array.cons stmt0 (rewriteBlock chosen) }
          else
            Just
              { nextIx: afterIdx
              , emitted: rewriteBlock (replaceFieldReads mutated false tmpId ctor.fields chosen)
              }
    Nothing ->
      let
        restStmts = Array.drop (ix + 2) stmts
      in
        if not (endsWithControlTransfer body1) then Nothing
        else if ctor.tag == tag1 then
          if not (onlyFieldReads tmpId body1) || hasTopDeclCapture tmpId ctor.fields body1 then
            Just { nextIx: Array.length stmts, emitted: Array.cons stmt0 (rewriteBlock body1) }
          else
            Just
              { nextIx: Array.length stmts
              , emitted: rewriteBlock (replaceFieldReads mutated false tmpId ctor.fields body1)
              }
        else if
          not (onlyFieldReads tmpId restStmts) || hasTopDeclCapture tmpId ctor.fields restStmts then
          Just { nextIx: Array.length stmts, emitted: Array.cons stmt0 (rewriteBlock restStmts) }
        else
          Just
            { nextIx: Array.length stmts
            , emitted: rewriteBlock (replaceFieldReads mutated false tmpId ctor.fields restStmts)
            }

tryRewriteConstTagTernary
  :: ConstTagMap
  -> Set JsIdent
  -> (Array JsStmt -> Array JsStmt)
  -> Array JsStmt
  -> Int
  -> Maybe RewriteStep
tryRewriteConstTagTernary constTags mutated rewriteBlock stmts ix = do
  stmt0 <- Array.index stmts ix
  Tuple tmpId (Tuple cond (Tuple eT eF)) <- matchTernaryBind stmt0
  info <- matchOneSided constTags cond eT eF
  stmt1 <- Array.index stmts (ix + 1)
  Tuple tag1 body1 <- matchTagIf tmpId stmt1
  stmt2 <- Array.index stmts (ix + 2)
  Tuple tag2 body2 <- matchTagIf tmpId stmt2
  let
    restStart = ix + 3
    hasTrailingFail = case Array.index stmts restStart of
      Just (JsExprStmt (JsRuntimeCall "fail" [])) -> true
      _ -> false
    afterIdx = if hasTrailingFail then restStart + 1 else restStart
    restStmts = Array.drop afterIdx stmts
  if countLocalRefsStmts tmpId restStmts > 0 || countLocalRefsStmts tmpId (Array.take ix stmts) > 0 then
    Nothing
  else if not (endsWithControlTransfer body1 && endsWithControlTransfer body2) then Nothing
  else do
    Tuple bodyCtor0 bodyOther <-
      if tag1 == info.ctor.tag && tag2 == info.otherTag then Just (Tuple body1 body2)
      else if tag1 == info.otherTag && tag2 == info.ctor.tag then Just (Tuple body2 body1)
      else Nothing
    let
      bodyCtor =
        if
          isImmutablePureExpr mutated info.ctorExpr
            && Set.isEmpty
              (Set.intersection (allBoundInStmts bodyCtor0) (localRefsInExpr info.ctorExpr)) then
          expandSelfRet tmpId info.ctorExpr bodyCtor0
        else bodyCtor0
    if
      not (onlyFieldReads tmpId bodyCtor)
        || hasTopDeclCapture tmpId info.ctor.fields bodyCtor then Nothing
    else
      let
        ctorBranch = rewriteBlock (replaceFieldReads mutated false tmpId info.ctor.fields bodyCtor)
        otherBranch =
          if countLocalRefsStmts tmpId bodyOther == 0 && info.otherPure then bodyOther
          else Array.cons (JsConst (NonEmptyArray.singleton (Tuple tmpId info.otherExpr))) bodyOther
      in
        Just
          { nextIx: afterIdx
          , emitted: [ JsIf info.ctorCond ctorBranch otherBranch ]
          }

expandSelfRet :: JsIdent -> JsExpr -> Array JsStmt -> Array JsStmt
expandSelfRet target repl = map go
  where
  go = case _ of
    JsReturn (Just (JsVar (Qualified Nothing id))) | id == target -> JsReturn (Just repl)
    JsIf c t f -> JsIf c (map go t) (map go f)
    other -> other

matchOneSided
  :: ConstTagMap
  -> JsExpr
  -> JsExpr
  -> JsExpr
  -> Maybe
       { ctorCond :: JsExpr
       , ctor :: CtorApp
       , ctorExpr :: JsExpr
       , otherTag :: Int
       , otherExpr :: JsExpr
       , otherPure :: Boolean
       }
matchOneSided constTags cond eT eF = case extractCtorApp eT, callConstTag constTags eF of
  Just c, Just { tag: otherTag, isPure: otherPure } | c.tag /= otherTag ->
    Just { ctorCond: cond, ctor: c, ctorExpr: eT, otherTag, otherExpr: eF, otherPure }
  _, _ -> case callConstTag constTags eT, extractCtorApp eF of
    Just { tag: otherTag, isPure: otherPure }, Just c | c.tag /= otherTag ->
      Just { ctorCond: negateCond cond, ctor: c, ctorExpr: eF, otherTag, otherExpr: eT, otherPure }
    _, _ -> Nothing

callConstTag :: ConstTagMap -> JsExpr -> Maybe ConstTagInfo
callConstTag constTags = case _ of
  JsCall (JsVar (Qualified Nothing fnId)) args -> do
    info <- Map.lookup fnId constTags
    let
      argsPure = Array.all
        ( case _ of
            JsArrayVal e -> isPureExpr e
            JsArraySpread e -> isPureExpr e
        )
        args
    Just { tag: info.tag, isPure: info.isPure && argsPure }
  _ -> Nothing

tryRewriteIifeChain
  :: ConstTagMap -> (Array JsStmt -> Array JsStmt) -> Array JsStmt -> Int -> Maybe RewriteStep
tryRewriteIifeChain constTags rewriteBlock stmts ix = do
  stmt0 <- Array.index stmts ix
  tmpId <- case matchTernaryCtorBind stmt0 of
    Just (Tuple id (Tuple _ (Tuple ctorT ctorF))) | ctorT.tag /= ctorF.tag -> Just id
    _ -> case matchTernaryBind stmt0 of
      Just (Tuple id (Tuple cond (Tuple eT eF)))
        | Just _ <- matchOneSided constTags cond eT eF -> Just id
      _ -> case matchIifeBind stmt0 of
        Just (Tuple id _) -> Just id
        Nothing -> Nothing
  case Array.index stmts (ix + 1) of
    Just (JsConst bs)
      | [ Tuple dstId (JsCall (JsArrow [] iifeBody) []) ] <- NonEmptyArray.toArray bs ->
          let
            restStmts = Array.drop (ix + 2) stmts
            iifeBound = allBoundInStmts iifeBody
            rhsRefs = localRefsInStmt stmt0
          in
            if
              countLocalRefsStmts tmpId restStmts > 0
                || countLocalRefsStmts tmpId (Array.take ix stmts) > 0
                || countLocalRefsStmts tmpId iifeBody == 0
                || Set.member tmpId iifeBound
                || not (Set.isEmpty (Set.intersection rhsRefs iifeBound)) then Nothing
            else
              let
                rewrittenBody = rewriteBlock (Array.cons stmt0 iifeBody)
              in
                if countLocalRefsStmts tmpId rewrittenBody > 0 then Nothing
                else
                  let
                    newStmt = JsConst
                      (NonEmptyArray.singleton (Tuple dstId (JsCall (JsArrow [] rewrittenBody) [])))
                  in
                    Just
                      { nextIx: Array.length stmts
                      , emitted: rewriteBlock (Array.cons newStmt restStmts)
                      }
    _ -> Nothing

matchTernaryBind :: JsStmt -> Maybe (Tuple JsIdent (Tuple JsExpr (Tuple JsExpr JsExpr)))
matchTernaryBind = case _ of
  JsConst bs | [ Tuple id (JsTernary c t f) ] <- NonEmptyArray.toArray bs ->
    Just (Tuple id (Tuple c (Tuple t f)))
  _ -> Nothing

matchTernaryCtorBind :: JsStmt -> Maybe (Tuple JsIdent (Tuple JsExpr (Tuple CtorApp CtorApp)))
matchTernaryCtorBind stmt = do
  Tuple id (Tuple c (Tuple t f)) <- matchTernaryBind stmt
  ct <- extractCtorApp t
  cf <- extractCtorApp f
  Just (Tuple id (Tuple c (Tuple ct cf)))

matchIifeBind :: JsStmt -> Maybe (Tuple JsIdent (Array JsStmt))
matchIifeBind = case _ of
  JsConst bs | [ Tuple id (JsCall (JsArrow [] body) []) ] <- NonEmptyArray.toArray bs ->
    Just (Tuple id body)
  _ -> Nothing
