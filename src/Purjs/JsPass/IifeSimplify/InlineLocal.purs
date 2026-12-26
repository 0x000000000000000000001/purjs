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
  , mapBlocksBottomUp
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
inlineTailLocalCalls :: Array JsStmt -> Array JsStmt
inlineTailLocalCalls stmts =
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
        , Array.length params == Array.length argExprs ->
            let
              prefix = Array.take (n - 2) stmts
              argRefs = foldl (\s e -> Set.union s (localRefsInExpr e)) Set.empty argExprs
            in
              if countLocalRefsStmts fnId prefix > 0 || Set.member fnId argRefs then stmts
              else
                let
                  outerDecls = Set.unions
                    [ declaredInStmts prefix, localRefsInStmts prefix, argRefs ]
                  outerUsed = Set.unions
                    [ outerDecls
                    , allDeclaredInStmts prefix
                    , localRefsInStmts prefix
                    , allBoundInStmts body
                    , localRefsInStmts body
                    , Set.fromFoldable params
                    ]
                in
                  prefix <> bindParams outerDecls outerUsed params argExprs
                    (BetaReduce.ensureReturn body)
      _, _ -> stmts

-- | Inline single-use non-recursive `const fn = (p...) => { body }; const res = fn(a...);`
-- | across all blocks (run after `TcoRecordOpt` and `ScalarInduction`).
inlineConstLocalCalls :: Array JsStmt -> Array JsStmt
inlineConstLocalCalls = mapBlocksBottomUp false rewriteConstBlock

rewriteConstBlock :: Array JsStmt -> Array JsStmt
rewriteConstBlock stmts = go 0 []
  where
  len = Array.length stmts

  go ix acc
    | ix >= len = acc
    | otherwise = case tryInlineConstAt stmts acc ix of
        Just emitted -> go (ix + 2) (acc <> emitted)
        Nothing -> case Array.index stmts ix of
          Just s -> go (ix + 1) (Array.snoc acc s)
          Nothing -> acc

tryInlineConstAt :: Array JsStmt -> Array JsStmt -> Int -> Maybe (Array JsStmt)
tryInlineConstAt stmts prefix ix = do
  stmt0 <- Array.index stmts ix
  stmt1 <- Array.index stmts (ix + 1)
  case stmt0, stmt1 of
    JsConst bs0, JsConst bs1
      | [ Tuple fnId (JsArrow params body) ] <- NonEmptyArray.toArray bs0
      , [ Tuple resId (JsCall (JsVar (Qualified Nothing callId)) args) ] <-
          NonEmptyArray.toArray bs1
      , fnId == callId
      , fnId /= resId
      , countLocalRefsStmts fnId body == 0
      , Just argExprs <- BetaReduce.extractPlainArgs args
      , Array.length params == Array.length argExprs ->
          let
            suffix = Array.drop (ix + 2) stmts
            argRefs = foldl (\s e -> Set.union s (localRefsInExpr e)) Set.empty argExprs
          in
            if
              countLocalRefsStmts fnId prefix > 0
                || countLocalRefsStmts fnId suffix > 0
                || Set.member fnId argRefs then
              Nothing
            else
              let
                outerDecls = Set.unions
                  [ Set.singleton resId
                  , declaredInStmts prefix
                  , localRefsInStmts prefix
                  , declaredInStmts suffix
                  , localRefsInStmts suffix
                  , argRefs
                  ]
                outerUsed = Set.unions
                  [ outerDecls
                  , allDeclaredInStmts prefix
                  , allDeclaredInStmts suffix
                  , allBoundInStmts body
                  , localRefsInStmts body
                  , Set.fromFoldable params
                  ]
                inlined = simplifyCopyInit (bindParams outerDecls outerUsed params argExprs body)
              in
                Just (lowerBoundBody outerUsed resId inlined)
    _, _ -> Nothing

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
          if not (Set.member p acc.decls) then Tuple p acc.body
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
