-- | General beta-reduction for arrow-returning IIFEs:
-- |   (() => { if (c) return (_) => e1; return (f) => f(v); })()(arg)
-- | pushes `(arg)` into each branch return, immediately beta-reducing any
-- | returned arrow `(p) => body` and direct callback calls `((x) => cbBody)(v)`
-- | so higher-order monadic binds (`Either`, `Maybe`, custom continuations)
-- | allocate zero closures.
module Purjs.JsPass.IifeSimplify.BetaReduce
  ( run
  , runOpt
  , ensureReturn
  , extractPlainArgs
  ) where

import Prelude

import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst (JsArrayElem(..), JsExpr(..), JsIdent(..), JsObjElem(..), JsStmt(..))
import Purjs.JsPass.AstUtil
  ( cannotFallThrough
  , countLocalRefsStmts
  , declaredInStmts
  , isSimpleAtom
  , localRefsInExpr
  , localRefsInStmts
  , mapArrayOpt
  , mapBlocksBottomUpOpt
  , mapExprsBottomUpOpt
  )
import Purjs.JsPass.Scope (allBoundInStmts, disjointRenderedNames)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

run :: Array JsStmt -> Array JsStmt
run stmts = fromMaybe stmts (runOpt stmts)

runOpt :: Array JsStmt -> Maybe (Array JsStmt)
runOpt stmts =
  case mapExprsBottomUpOpt betaReduceExprOpt stmts of
    Nothing -> mapBlocksBottomUpOpt false flattenWrappedReturnIifeOpt stmts
    Just s1 -> Just (fromMaybe s1 (mapBlocksBottomUpOpt false flattenWrappedReturnIifeOpt s1))

flattenWrappedReturnIifeOpt :: Array JsStmt -> Maybe (Array JsStmt)
flattenWrappedReturnIifeOpt stmts = mapArrayOpt
  ( \stmt -> case stmt of
      JsReturn (Just (JsObject [ JsObjProp prop (JsCall (JsArrow [] body) []) ]))
        | Just wrapped <- wrapAllReturns (\e -> JsObject [ JsObjProp prop e ]) body ->
            Just (JsReturn (Just (JsCall (JsArrow [] wrapped) [])))
      _ -> Nothing
  )
  stmts

wrapAllReturns :: (JsExpr -> JsExpr) -> Array JsStmt -> Maybe (Array JsStmt)
wrapAllReturns wrap = go []
  where
  go acc stmts = case A.uncons stmts of
    Nothing -> Just acc
    Just { head, tail } -> case head of
      JsReturn Nothing -> Nothing
      JsReturn (Just e) -> go (A.snoc acc (JsReturn (Just (wrap e)))) tail
      JsIf c t f -> do
        t' <- wrapAllReturns wrap t
        f' <- wrapAllReturns wrap f
        go (A.snoc acc (JsIf c t' f')) tail
      JsWhile _ _ -> Nothing
      JsFor _ -> Nothing
      JsForIn _ -> Nothing
      other -> go (A.snoc acc other) tail

betaReduceExprOpt :: JsExpr -> Maybe JsExpr
betaReduceExprOpt = case _ of
  JsCall (JsCall (JsArrow [] body) []) []
    | Just reduced <- tryFlattenNullaryReturnIife body ->
        Just (JsCall (JsArrow [] reduced) [])
  JsCall (JsCall (JsArrow [] body) []) argElems
    | Just argExprs <- extractPlainArgs argElems
    , A.length argExprs == 1
    , Just arg0 <- A.head argExprs
    , Just reduced <- tryPushArgIntoIife body arg0 ->
        Just (JsCall (JsArrow [] reduced) [])
  JsCall tern@(JsTernary _ _ _) argElems
    | Just argExprs <- extractPlainArgs argElems
    , A.length argExprs == 1
    , Just arg0 <- A.head argExprs
    , Just stmts <- ternaryToArrowStmts tern
    , Just reduced <- tryPushArgIntoIife stmts arg0 ->
        Just (JsCall (JsArrow [] reduced) [])
  JsCall (JsArrow params body) argElems
    | Just argExprs <- extractPlainArgs argElems
    , A.length params == A.length argExprs
    , [ JsReturn (Just retExpr) ] <- body
    , A.all isSimpleAtom argExprs
    , Set.isEmpty (Set.intersection (Set.fromFoldable params) (allArgRefs argExprs)) ->
        -- Direct single-expression beta-reduction when arguments are atoms
        -- and params don't collide with argument references (avoiding TDZ).
        Just (JsCall (JsArrow [] (bindParamsStmts params argExprs [ JsReturn (Just retExpr) ])) [])
  _ -> Nothing

tryFlattenNullaryReturnIife :: Array JsStmt -> Maybe (Array JsStmt)
tryFlattenNullaryReturnIife body = case A.unsnoc body of
  Just { init, last: JsReturn (Just (JsArrow [] innerBody)) }
    | not (anyReturnIn init)
    , disjointRenderedNames (declaredInStmts init) (declaredInStmts innerBody)
    , disjointRenderedNames (localRefsInStmts init) (declaredInStmts innerBody) ->
        Just (init <> innerBody)
  _ -> tryInlineMultiNullaryArrows body
  where
  anyReturnIn = A.any \s -> case s of
    JsReturn _ -> true
    JsIf _ t f -> anyReturnIn t || anyReturnIn f
    JsWhile _ b -> anyReturnIn b
    JsFor r -> anyReturnIn r.body
    JsForIn r -> anyReturnIn r.body
    _ -> false

-- | Flatten multi-branch `(() => { if (c) { ... return () => b1; } return () => b2; })()()`
-- | when every return in the outer IIFE returns a nullary arrow `() => inner`.
tryInlineMultiNullaryArrows :: Array JsStmt -> Maybe (Array JsStmt)
tryInlineMultiNullaryArrows body =
  if not (allReturnsNullary body) then Nothing
  else Just (inlineBlock Set.empty body)
  where
  allReturnsNullary = go false
    where
    go seen stmts = case A.uncons stmts of
      Nothing -> seen
      Just { head, tail } -> case head of
        JsReturn (Just (JsArrow [] _)) -> go true tail
        JsReturn _ -> false
        JsIf _ t f ->
          (not (hasAnyRet t) || allReturnsNullary t)
            && (not (hasAnyRet f) || allReturnsNullary f)
            && go (seen || hasAnyRet t || hasAnyRet f) tail
        JsWhile _ b -> not (hasAnyRet b) && go seen tail
        JsFor r -> not (hasAnyRet r.body) && go seen tail
        JsForIn r -> not (hasAnyRet r.body) && go seen tail
        _ -> go seen tail

  hasAnyRet = A.any \s -> case s of
    JsReturn _ -> true
    JsIf _ t f -> hasAnyRet t || hasAnyRet f
    JsWhile _ b -> hasAnyRet b
    JsFor r -> hasAnyRet r.body
    JsForIn r -> hasAnyRet r.body
    _ -> false

  inlineBlock outerDecls stmts =
    let
      blkDecls = Set.unions [ outerDecls, declaredInStmts stmts, localRefsInStmts stmts ]
    in
      A.concatMap (rwStmt blkDecls) stmts

  rwStmt outerDecls = case _ of
    JsReturn (Just (JsArrow [] innerBody)) ->
      let
        innerDecls = declaredInStmts innerBody
      in
        if disjointRenderedNames outerDecls innerDecls then
          ensureReturn innerBody
        else
          [ JsReturn (Just (JsCall (JsArrow [] innerBody) [])) ]
    JsIf c t f ->
      [ JsIf c (inlineBlock outerDecls t) (inlineBlock outerDecls f) ]
    other -> [ other ]

tryPushArgIntoIife :: Array JsStmt -> JsExpr -> Maybe (Array JsStmt)
tryPushArgIntoIife body argExpr = do
  let info = inspectReturns body
  if not info.ok || info.retCount == 0 || info.arrowCount == 0 then Nothing
  else if info.argUses <= 1 || isSimpleAtom argExpr then
    let
      argFree = localRefsInExpr argExpr
      bodyBound = allBoundInStmts body
      argDecls = case argExpr of
        JsArrow ps b -> Set.union (Set.fromFoldable ps) (declaredInStmts b)
        _ -> Set.empty
    in
      if
        info.argUses > 0 &&
          ( not (Set.isEmpty (Set.intersection bodyBound argFree))
              || not (Set.isEmpty (Set.intersection bodyBound argDecls))
          ) then
        Nothing
      else Just (rewriteReturns argExpr body)
  else
    let
      argId = JsGenIdent "$iife_arg"
      argVar = JsVar (Qualified Nothing argId)
    in
      if Set.member argId (Set.union (localRefsInStmts body) (allBoundInStmts body)) then Nothing
      else Just
        ( [ JsConst (NEA.singleton (Tuple argId argExpr)) ]
            <> rewriteReturns argVar body
        )

type RetInfo =
  { ok :: Boolean
  , retCount :: Int
  , arrowCount :: Int
  , argUses :: Int
  }

inspectReturns :: Array JsStmt -> RetInfo
inspectReturns = foldl step { ok: true, retCount: 0, arrowCount: 0, argUses: 0 }
  where
  step acc stmt
    | not acc.ok = acc
    | otherwise = case stmt of
        JsReturn Nothing -> acc { ok = false }
        JsReturn (Just (JsArrow [ p ] b)) ->
          let
            uses = countLocalRefsStmts p b
          in
            acc
              { retCount = acc.retCount + 1
              , arrowCount = acc.arrowCount + 1
              , argUses = acc.argUses + if uses > 0 then 1 else 0
              }
        JsReturn (Just _) ->
          acc { retCount = acc.retCount + 1, argUses = acc.argUses + 1 }
        JsIf _ t f ->
          let
            rt = inspectReturns t
            rf = inspectReturns f
          in
            { ok: acc.ok && rt.ok && rf.ok
            , retCount: acc.retCount + rt.retCount + rf.retCount
            , arrowCount: acc.arrowCount + rt.arrowCount + rf.arrowCount
            , argUses: acc.argUses + rt.argUses + rf.argUses
            }
        JsWhile _ b ->
          let
            rb = inspectReturns b
          in
            if rb.retCount > 0 then acc { ok = false } else acc
        JsFor r ->
          let
            rb = inspectReturns r.body
          in
            if rb.retCount > 0 then acc { ok = false } else acc
        JsForIn r ->
          let
            rb = inspectReturns r.body
          in
            if rb.retCount > 0 then acc { ok = false } else acc
        _ -> acc

allArgRefs :: Array JsExpr -> Set.Set JsIdent
allArgRefs = foldl (\s e -> Set.union s (localRefsInExpr e)) Set.empty

rewriteReturns :: JsExpr -> Array JsStmt -> Array JsStmt
rewriteReturns argExpr = A.concatMap rwStmt
  where
  rwStmt = case _ of
    JsReturn (Just (JsArrow [ p ] armBody)) ->
      let
        uses = countLocalRefsStmts p armBody
        armRet = ensureReturn armBody
      in
        if uses == 0 then armRet
        else case armBody, argExpr of
          [ JsReturn (Just (JsCall (JsVar (Qualified Nothing fId)) callArgs)) ],
          JsArrow cbParams cbBody
            | fId == p
            , Just plainCallArgs <- extractPlainArgs callArgs
            , A.length cbParams == A.length plainCallArgs
            , Set.isEmpty (Set.intersection (Set.fromFoldable cbParams) (allArgRefs plainCallArgs)) ->
                bindParamsStmts cbParams plainCallArgs (ensureReturn cbBody)
          _, _ ->
            [ JsConst (NEA.singleton (Tuple p argExpr)) ] <> armRet
    JsReturn (Just e) ->
      [ JsReturn (Just (JsCall e [ JsArrayVal argExpr ])) ]
    JsIf c t f ->
      [ JsIf c (rewriteReturns argExpr t) (rewriteReturns argExpr f) ]
    other -> [ other ]

-- | Append `return undefined;` when a spliced function body can fall off the
-- | end without returning (e.g. tail-position `ST.for`, `ST.while`, `ST.foreach`,
-- | `Effect.forE`, `Effect.whileE`, `Effect.foreachE`, or `Effect.untilE`).
ensureReturn :: Array JsStmt -> Array JsStmt
ensureReturn body =
  if cannotFallThrough body then body
  else A.snoc body (JsReturn (Just JsUndefined))

bindParamsStmts :: Array JsIdent -> Array JsExpr -> Array JsStmt -> Array JsStmt
bindParamsStmts params args body =
  map (\(Tuple p a) -> JsConst (NEA.singleton (Tuple p a))) (A.zip params args) <> body

extractPlainArgs :: Array JsArrayElem -> Maybe (Array JsExpr)
extractPlainArgs elems =
  let
    vals = A.mapMaybe
      ( case _ of
          JsArrayVal e -> Just e
          JsArraySpread _ -> Nothing
      )
      elems
  in
    if A.length vals == A.length elems then Just vals else Nothing

-- | Convert a ternary whose leaves are 1-arg arrows (or `$runtime.fail()`)
-- | into `if/else` statements so `tryPushArgIntoIife` can distribute an
-- | immediately applied argument (e.g. `bindEither` CPS chains) with zero closures.
ternaryToArrowStmts :: JsExpr -> Maybe (Array JsStmt)
ternaryToArrowStmts expr = do
  res <- go expr
  if res.hasArrow then Just res.stmts else Nothing
  where
  go = case _ of
    JsTernary c t f -> do
      rt <- go t
      rf <- go f
      Just { hasArrow: rt.hasArrow || rf.hasArrow, stmts: [ JsIf c rt.stmts rf.stmts ] }
    arr@(JsArrow [ _ ] _) -> Just { hasArrow: true, stmts: [ JsReturn (Just arr) ] }
    failExpr@(JsRuntimeCall "fail" []) -> Just { hasArrow: false, stmts: [ JsExprStmt failExpr ] }
    _ -> Nothing
