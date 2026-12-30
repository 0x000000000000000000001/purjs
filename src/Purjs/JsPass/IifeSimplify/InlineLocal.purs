-- | Single-use non-recursive local arrow inlining for `Purjs.JsPass.IifeSimplify`:
-- | 1. Tail calls: `const fn = (p...) => { body }; return fn(a...);`
-- | 2. Value-bound calls: `const fn = (p...) => { body }; const r = fn(a...);`
-- |    (e.g. TCO `while (true)` scanners inlined inside outer `ST.while` loops,
-- |    eliminating per-iteration arrow closure allocations).
module Purjs.JsPass.IifeSimplify.InlineLocal
  ( inlineTailLocalCalls
  , inlineConstLocalCalls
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
  ( JsExpr(..)
  , JsIdent
  , JsStmt(..)
  , identToString
  )
import Purjs.JsPass.AstUtil
  ( countLocalRefsStmts
  , declaredInStmts
  , hasReturnInStmts
  , localRefsInExpr
  , localRefsInStmts
  , mapBlocksBottomUpWithParams
  , substStmts
  )
import Purjs.JsPass.IifeSimplify.BetaReduce as BetaReduce
import Purjs.JsPass.Scope
  ( allBoundInStmts
  , allDeclaredInStmts
  , pickFresh
  , renameCollidingDecls
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

-- | Inline `const fn = (p1, ...) => { <non-recursive body> }; return fn(a1, ...);`
-- | when `fn` is defined immediately before its sole tail call.
inlineTailLocalCalls :: Set JsIdent -> Array JsStmt -> Array JsStmt
inlineTailLocalCalls scopeParams stmts =
  let
    n = Array.length stmts
  in
    if n < 2 then stmts
    else case Array.index stmts (n - 2), Array.index stmts (n - 1) of
      Just (JsConst bs), Just (JsReturn (Just (JsCall (JsVar (Qualified Nothing callId)) args)))
        | [ Tuple fnId (JsArrow params body) ] <- NonEmptyArray.toArray bs
        , fnId == callId
        , countLocalRefsStmts fnId body == 0
        , Just argExprs <- BetaReduce.extractPlainArgs args
        , Array.length argExprs <= Array.length params ->
            let
              prefix = Array.take (n - 2) stmts
              argRefs = foldl (\s e -> Set.union s (localRefsInExpr e)) Set.empty argExprs
              paddedArgs = argExprs <> Array.replicate (Array.length params - Array.length argExprs)
                JsUndefined
            in
              if countLocalRefsStmts fnId prefix > 0 || Set.member fnId argRefs then stmts
              else
                let
                  outerDecls = Set.unions
                    [ scopeParams, declaredInStmts prefix, localRefsInStmts prefix, argRefs ]
                  outerUsed = Set.unions
                    [ outerDecls
                    , allDeclaredInStmts prefix
                    , localRefsInStmts prefix
                    , allBoundInStmts body
                    , localRefsInStmts body
                    , Set.fromFoldable params
                    ]
                in
                  prefix <> bindParams outerDecls outerUsed params paddedArgs
                    (BetaReduce.ensureReturn body)
      _, _ -> stmts

-- | Inline single-use non-recursive `const fn = (p...) => { body }; const res = fn(a...);`
-- | across all blocks (run after `TcoRecordOpt` and `ScalarInduction`).
inlineConstLocalCalls :: Array JsStmt -> Array JsStmt
inlineConstLocalCalls = mapBlocksBottomUpWithParams false rewriteConstBlock

rewriteConstBlock :: Set JsIdent -> Array JsStmt -> Array JsStmt
rewriteConstBlock scopeParams stmts = go 0 []
  where
  len = Array.length stmts

  go ix acc
    | ix >= len = acc
    | otherwise = case tryInlineConstAt scopeParams stmts acc ix of
        Just { consumed, emitted } -> go (ix + consumed) (acc <> emitted)
        Nothing -> case Array.index stmts ix of
          Just s -> go (ix + 1) (Array.snoc acc s)
          Nothing -> acc

tryInlineConstAt
  :: Set JsIdent
  -> Array JsStmt
  -> Array JsStmt
  -> Int
  -> Maybe { consumed :: Int, emitted :: Array JsStmt }
tryInlineConstAt scopeParams stmts prefix ix = do
  stmt0 <- Array.index stmts ix
  case stmt0 of
    JsConst bs0
      | [ Tuple fnId (JsArrow params body) ] <- NonEmptyArray.toArray bs0
      , countLocalRefsStmts fnId body == 0 ->
          case tryMatchCallAt scopeParams stmts prefix ix fnId params body 1 of
            Just r -> Just r
            Nothing -> tryMatchCallAt scopeParams stmts prefix ix fnId params body 2
    _ -> Nothing

tryMatchCallAt
  :: Set JsIdent
  -> Array JsStmt
  -> Array JsStmt
  -> Int
  -> JsIdent
  -> Array JsIdent
  -> Array JsStmt
  -> Int
  -> Maybe { consumed :: Int, emitted :: Array JsStmt }
tryMatchCallAt scopeParams stmts prefix ix fnId params body gap = do
  let
    mid = Array.slice (ix + 1) (ix + gap) stmts
    callIx = ix + gap
  stmtCall <- Array.index stmts callIx
  let suffix = Array.drop (callIx + 1) stmts
  if countLocalRefsStmts fnId mid > 0 then Nothing
  else case stmtCall of
    JsConst bs1
      | [ Tuple resId (JsCall (JsVar (Qualified Nothing callId)) args) ] <-
          NonEmptyArray.toArray bs1
      , fnId == callId
      , fnId /= resId
      , Just argExprs <- BetaReduce.extractPlainArgs args
      , Array.length params == Array.length argExprs ->
          inlineCallInto scopeParams mid prefix suffix fnId resId true params body argExprs
            (gap + 1)
    JsExprStmt
      (JsAssign (JsVar (Qualified Nothing resId)) (JsCall (JsVar (Qualified Nothing callId)) args))
      | fnId == callId
      , fnId /= resId
      , Just argExprs <- BetaReduce.extractPlainArgs args
      , Array.length params == Array.length argExprs ->
          inlineCallInto scopeParams mid prefix suffix fnId resId false params body argExprs
            (gap + 1)
    _ -> Nothing

inlineCallInto
  :: Set JsIdent
  -> Array JsStmt
  -> Array JsStmt
  -> Array JsStmt
  -> JsIdent
  -> JsIdent
  -> Boolean
  -> Array JsIdent
  -> Array JsStmt
  -> Array JsExpr
  -> Int
  -> Maybe { consumed :: Int, emitted :: Array JsStmt }
inlineCallInto scopeParams mid prefix suffix fnId resId isConst params body argExprs consumed =
  let
    argRefs = foldl (\s e -> Set.union s (localRefsInExpr e)) Set.empty argExprs
    midDecls = declaredInStmts mid
    bodyFree = Set.difference (localRefsInStmts body) (Set.fromFoldable params)
  in
    if
      countLocalRefsStmts fnId prefix > 0
        || countLocalRefsStmts fnId suffix > 0
        || Set.member fnId argRefs
        || not (Set.isEmpty (Set.intersection midDecls bodyFree)) then
      Nothing
    else
      let
        outerDecls = Set.unions
          [ scopeParams
          , Set.singleton resId
          , declaredInStmts prefix
          , localRefsInStmts prefix
          , declaredInStmts mid
          , localRefsInStmts mid
          , declaredInStmts suffix
          , localRefsInStmts suffix
          , argRefs
          ]
        outerUsed = Set.unions
          [ outerDecls
          , allDeclaredInStmts prefix
          , allDeclaredInStmts mid
          , allDeclaredInStmts suffix
          , allBoundInStmts body
          , localRefsInStmts body
          , Set.fromFoldable params
          ]
        inlined = simplifyCopyInit (bindParams outerDecls outerUsed params argExprs body)
        lowered =
          if isConst then lowerBoundBody outerUsed resId inlined
          else lowerAssignBody outerUsed resId inlined
      in
        Just { consumed, emitted: mid <> lowered }

lowerAssignBody :: Set JsIdent -> JsIdent -> Array JsStmt -> Array JsStmt
lowerAssignBody used lhsId body =
  let
    resVar = JsVar (Qualified Nothing lhsId)
    outId =
      if Set.member lhsId (allBoundInStmts body) then
        pickFresh (Set.union used (allBoundInStmts body)) (identToString lhsId <> "$r")
      else lhsId
    needTmp = outId /= lhsId
    initLet = if needTmp then [ JsLet (NonEmptyArray.singleton (Tuple outId Nothing)) ] else []
    finalize =
      if not needTmp then []
      else [ JsExprStmt (JsAssign resVar (JsVar (Qualified Nothing outId))) ]
  in
    case Array.unsnoc body of
      Just { init, last: JsReturn (Just e) } | not (hasReturnInStmts init) ->
        Array.snoc init (JsExprStmt (JsAssign resVar e))
      Just { init, last: JsWhile (JsBool true) loopBody }
        | not (hasReturnInStmts init) && returnsOnlyAtLoopTop loopBody ->
            initLet <> init <> [ JsWhile (JsBool true) (rewriteReturns outId Nothing loopBody) ]
              <> finalize
      _ ->
        if not (hasReturnInStmts body) then
          Array.snoc body (JsExprStmt (JsAssign resVar JsUndefined))
        else
          let
            lbl = pickFreshLabel (collectLabels body) "$inl"
          in
            initLet <> [ JsLabeled lbl (rewriteReturns outId (Just lbl) body) ] <> finalize

lowerBoundBody :: Set JsIdent -> JsIdent -> Array JsStmt -> Array JsStmt
lowerBoundBody used resId body =
  let
    outId =
      if Set.member resId (allBoundInStmts body) then
        pickFresh (Set.union used (allBoundInStmts body)) (identToString resId <> "$r")
      else resId
    finalize =
      if outId == resId then []
      else [ JsConst (NonEmptyArray.singleton (Tuple resId (JsVar (Qualified Nothing outId)))) ]
  in
    case Array.unsnoc body of
      Just { init, last: JsReturn (Just e) } | not (hasReturnInStmts init) ->
        Array.snoc init (JsConst (NonEmptyArray.singleton (Tuple resId e)))
      Just { init, last: JsWhile (JsBool true) loopBody }
        | not (hasReturnInStmts init) && returnsOnlyAtLoopTop loopBody ->
            let
              loopBody' = rewriteReturns outId Nothing loopBody
            in
              [ JsLet (NonEmptyArray.singleton (Tuple outId Nothing)) ]
                <> init
                <> [ JsWhile (JsBool true) loopBody' ]
                <> finalize
      _ ->
        if not (hasReturnInStmts body) then
          Array.snoc body (JsConst (NonEmptyArray.singleton (Tuple resId JsUndefined)))
        else
          let
            lbl = pickFreshLabel (collectLabels body) "$inl"
            body' = rewriteReturns outId (Just lbl) body
          in
            [ JsLet (NonEmptyArray.singleton (Tuple outId Nothing)), JsLabeled lbl body' ]
              <> finalize

-- | Fold `const p$copy = expr; let p = p$copy;` when `p$copy` is not referenced later.
simplifyCopyInit :: Array JsStmt -> Array JsStmt
simplifyCopyInit = go 0 []
  where
  go ix acc stmts = case Array.index stmts ix, Array.index stmts (ix + 1) of
    Just (JsConst bs), Just (JsLet ls)
      | [ Tuple cId rhs ] <- NonEmptyArray.toArray bs
      , [ Tuple lId (Just (JsVar (Qualified Nothing vId))) ] <- NonEmptyArray.toArray ls
      , cId == vId
      , not (Set.member lId (localRefsInExpr rhs))
      , countLocalRefsStmts cId (Array.drop (ix + 2) stmts) == 0 ->
          go (ix + 2)
            (Array.snoc acc (JsLet (NonEmptyArray.singleton (Tuple lId (Just rhs)))))
            stmts
    Just s, _ -> go (ix + 1) (Array.snoc acc s) stmts
    Nothing, _ -> acc

returnsOnlyAtLoopTop :: Array JsStmt -> Boolean
returnsOnlyAtLoopTop = Array.all case _ of
  JsIf _ t f -> returnsOnlyAtLoopTop t && returnsOnlyAtLoopTop f
  JsLabeled _ b -> returnsOnlyAtLoopTop b
  JsWhile _ b -> not (hasReturnInStmts b)
  JsFor r -> not (hasReturnInStmts r.body)
  JsForIn r -> not (hasReturnInStmts r.body)
  _ -> true

rewriteReturns :: JsIdent -> Maybe String -> Array JsStmt -> Array JsStmt
rewriteReturns resId mbLabel = Array.concatMap rwStmt
  where
  resVar = JsVar (Qualified Nothing resId)
  exitStmt = case mbLabel of
    Nothing -> JsBreak
    Just lbl -> JsBreakLabel lbl

  rwStmt = case _ of
    JsReturn (Just e) -> [ JsExprStmt (JsAssign resVar e), exitStmt ]
    JsReturn Nothing -> [ JsExprStmt (JsAssign resVar JsUndefined), exitStmt ]
    JsIf c t f -> [ JsIf c (rewriteReturns resId mbLabel t) (rewriteReturns resId mbLabel f) ]
    JsWhile c b -> [ JsWhile c (rewriteReturns resId mbLabel b) ]
    JsFor r -> [ JsFor r { body = rewriteReturns resId mbLabel r.body } ]
    JsForIn r -> [ JsForIn r { body = rewriteReturns resId mbLabel r.body } ]
    JsLabeled l b -> [ JsLabeled l (rewriteReturns resId mbLabel b) ]
    other -> [ other ]

collectLabels :: Array JsStmt -> Set String
collectLabels = foldl step Set.empty
  where
  step acc = case _ of
    JsLabeled l b -> Set.insert l (Set.union acc (collectLabels b))
    JsIf _ t f -> Set.union acc (Set.union (collectLabels t) (collectLabels f))
    JsWhile _ b -> Set.union acc (collectLabels b)
    JsFor r -> Set.union acc (collectLabels r.body)
    JsForIn r -> Set.union acc (collectLabels r.body)
    _ -> acc

pickFreshLabel :: Set String -> String -> String
pickFreshLabel used base = go 0
  where
  go n =
    let
      cand = if n == 0 then base else base <> show n
    in
      if Set.member cand used then go (n + 1) else cand

bindParams
  :: Set JsIdent -> Set JsIdent -> Array JsIdent -> Array JsExpr -> Array JsStmt -> Array JsStmt
bindParams decls0 used0 params argExprs body0 =
  let
    step acc (Tuple p arg) =
      let
        Tuple p' body' =
          if not (Set.member (identToString p) (Set.map identToString acc.decls)) then
            Tuple p acc.body
          else
            let
              fresh = pickFresh acc.used (identToString p <> "$i")
            in
              Tuple fresh (substStmts p (JsVar (Qualified Nothing fresh)) acc.body)
      in
        { decls: Set.insert p' acc.decls
        , used: Set.insert p' acc.used
        , binds: Array.snoc acc.binds (JsConst (NonEmptyArray.singleton (Tuple p' arg)))
        , body: body'
        }
    paramRes = foldl step { decls: decls0, used: used0, binds: [], body: body0 }
      (Array.zip params argExprs)
  in
    paramRes.binds <> renameCollidingDecls paramRes.decls paramRes.used paramRes.body
