-- | General beta-reduction for arrow-returning IIFEs:
-- |   (() => { if (c) return (_) => e1; return (f) => f(v); })()(arg)
-- | pushes `(arg)` into each branch return, immediately beta-reducing any
-- | returned arrow `(p) => body` and direct callback calls `((x) => cbBody)(v)`
-- | so higher-order monadic binds (`Either`, `Maybe`, custom continuations)
-- | allocate zero closures.
module Purjs.JsPass.IifeSimplify.BetaReduce
  ( run
  ) where

import Prelude

import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..))
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst (JsArrayElem(..), JsExpr(..), JsIdent(..), JsStmt(..))
import Purjs.JsPass.AstUtil
  ( countLocalRefsStmts
  , declaredInStmts
  , isSimpleAtom
  , localRefsInExpr
  , localRefsInStmts
  , mapExprsBottomUp
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

run :: Array JsStmt -> Array JsStmt
run = mapExprsBottomUp betaReduceExpr

betaReduceExpr :: JsExpr -> JsExpr
betaReduceExpr = case _ of
  JsCall (JsCall (JsArrow [] body) []) argElems
    | Just argExprs <- extractPlainArgs argElems
    , A.length argExprs == 1
    , Just arg0 <- A.head argExprs
    , Just reduced <- tryPushArgIntoIife body arg0 ->
        JsCall (JsArrow [] reduced) []
  JsCall (JsArrow params body) argElems
    | Just argExprs <- extractPlainArgs argElems
    , A.length params == A.length argExprs
    , Just [ JsReturn (Just retExpr) ] <- Just body
    , A.all isSimpleAtom argExprs ->
        -- Direct single-expression beta-reduction when arguments are atoms
        -- and params don't collide with inner bindings.
        JsCall (JsArrow [] (bindParamsStmts params argExprs [ JsReturn (Just retExpr) ])) []
  other -> other

tryPushArgIntoIife :: Array JsStmt -> JsExpr -> Maybe (Array JsStmt)
tryPushArgIntoIife body argExpr = do
  let info = inspectReturns body
  if not info.ok || info.retCount == 0 || info.arrowCount == 0 then Nothing
  else if info.argUses <= 1 || isSimpleAtom argExpr then
    let
      argFree = localRefsInExpr argExpr
      bodyDecls = declaredInStmts body
      argDecls = case argExpr of
        JsArrow ps b -> Set.union (Set.fromFoldable ps) (declaredInStmts b)
        _ -> Set.empty
    in
      if info.argUses > 0 && (hasCaptureCollision argFree body || not (Set.isEmpty (Set.intersection bodyDecls argDecls))) then
        Nothing
      else Just (rewriteReturns argExpr body)
  else
    let
      argId = JsGenIdent "$iife_arg"
      argVar = JsVar (Qualified Nothing argId)
    in
      if Set.member argId (localRefsInStmts body) then Nothing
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

-- | Guard against any `const`/`let` inside `body` shadowing a free variable of `argExpr`.
hasCaptureCollision :: Set.Set JsIdent -> Array JsStmt -> Boolean
hasCaptureCollision argFree = A.any checkStmt
  where
  checkStmt = case _ of
    JsConst bs -> A.any (\(Tuple id _) -> Set.member id argFree) (NEA.toArray bs)
    JsLet bs -> A.any (\(Tuple id _) -> Set.member id argFree) (NEA.toArray bs)
    JsIf _ t f -> A.any checkStmt t || A.any checkStmt f
    _ -> false

rewriteReturns :: JsExpr -> Array JsStmt -> Array JsStmt
rewriteReturns argExpr = A.concatMap rwStmt
  where
  rwStmt = case _ of
    JsReturn (Just (JsArrow [ p ] armBody)) ->
      let
        uses = countLocalRefsStmts p armBody
      in
        if uses == 0 then armBody
        else case armBody, argExpr of
          [ JsReturn (Just (JsCall (JsVar (Qualified Nothing fId)) callArgs)) ],
          JsArrow cbParams cbBody
            | fId == p
            , Just plainCallArgs <- extractPlainArgs callArgs
            , A.length cbParams == A.length plainCallArgs ->
                bindParamsStmts cbParams plainCallArgs cbBody
          _, _ ->
            [ JsConst (NEA.singleton (Tuple p argExpr)) ] <> armBody
    JsReturn (Just e) ->
      [ JsReturn (Just (JsCall e [ JsArrayVal argExpr ])) ]
    JsIf c t f ->
      [ JsIf c (rewriteReturns argExpr t) (rewriteReturns argExpr f) ]
    other -> [ other ]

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
