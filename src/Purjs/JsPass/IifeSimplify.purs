-- | IIFE simplification and block flattening:
-- | 1. Expression IIFEs `(() => { if (c) return a; return b; })()` -> `c ? a : b`
-- |    and `(() => { return e; })()` -> `e`.
-- | 2. Statement-position IIFEs (`return (() => { ... })()`, `(() => { ... })()`,
-- |    `const x = (() => { ... return e; })()`, and unary/binary expressions
-- |    wrapping return-free IIFEs in `return`) flattened directly into the
-- |    enclosing block with capture-avoiding alpha-renaming on name collisions.
-- | 3. Single-use non-recursive tail-called local functions
-- |    (`const go = (a, b) => { ... }; return go(x, y);`) inlined directly into
-- |    the enclosing function (eliminating per-call closures on TCO loops).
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
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsStmt(..)
  , identToString
  )
import Purjs.JsPass.IifeSimplify.BetaReduce as BetaReduce
import Purjs.JsPass.AstUtil
  ( countLocalRefsStmts
  , declaredInStmts
  , endsWithControlTransfer
  , hasReturnInStmts
  , isPureExpr
  , localRefsInExpr
  , localRefsInStmts
  , mapBlocksBottomUp
  , mapExprsBottomUp
  , substExpr
  , substStmts
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

run :: Array JsStmt -> Array JsStmt
run = mapExprsBottomUp simplifyIifeExpr <<< mapBlocksBottomUp false flattenBlock <<< BetaReduce.run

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
    initUsed = Set.union initDecls (Set.union (allDeclaredInStmts stmts) (localRefsInStmts stmts))
    res = foldl step { decls: initDecls, used: initUsed, out: [] } stmts
  in
    inlineTailLocalCalls res.out
  where
  spliceBody acc body =
    let
      renamed = renameCollidingDecls acc.decls acc.used body
      newDecls = declaredInStmts renamed
    in
      { decls: Set.union acc.decls newDecls
      , used: Set.union acc.used (Set.union newDecls (allDeclaredInStmts renamed))
      , body: renamed
      }

  step acc stmt = case stmt of
    JsReturn (Just (JsCall (JsArrow [] body) [])) ->
      let
        sp = spliceBody acc body
      in
        { decls: sp.decls, used: sp.used, out: acc.out <> sp.body }
    JsReturn (Just (JsBinary op (JsCall (JsArrow [] body) []) rhs))
      | Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
      , not (hasReturnInStmts init)
      , isPureExpr rhs ->
          let
            forbidden = Set.union acc.decls (localRefsInExpr rhs)
            used0 = Set.union acc.used (localRefsInExpr rhs)
            res = renameCollidingInitAndExpr forbidden used0 init retExpr
            newDecls = declaredInStmts res.init
          in
            { decls: Set.union acc.decls newDecls
            , used: Set.union used0 (allDeclaredInStmts res.init)
            , out: acc.out <> res.init <> [ JsReturn (Just (JsBinary op res.expr rhs)) ]
            }
    JsReturn (Just (JsBinary op lhs (JsCall (JsArrow [] body) [])))
      | op /= JsAnd && op /= JsOr
      , Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
      , not (hasReturnInStmts init)
      , isPureExpr lhs ->
          let
            forbidden = Set.union acc.decls (localRefsInExpr lhs)
            used0 = Set.union acc.used (localRefsInExpr lhs)
            res = renameCollidingInitAndExpr forbidden used0 init retExpr
            newDecls = declaredInStmts res.init
          in
            { decls: Set.union acc.decls newDecls
            , used: Set.union used0 (allDeclaredInStmts res.init)
            , out: acc.out <> res.init <> [ JsReturn (Just (JsBinary op lhs res.expr)) ]
            }
    JsReturn (Just (JsUnary op (JsCall (JsArrow [] body) [])))
      | Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
      , not (hasReturnInStmts init) ->
          let
            res = renameCollidingInitAndExpr acc.decls acc.used init retExpr
            newDecls = declaredInStmts res.init
          in
            { decls: Set.union acc.decls newDecls
            , used: Set.union acc.used (allDeclaredInStmts res.init)
            , out: acc.out <> res.init <> [ JsReturn (Just (JsUnary op res.expr)) ]
            }
    JsExprStmt (JsAssign lhs@(JsVar (Qualified Nothing lhsId)) (JsCall (JsArrow [] body) [])) ->
      case rewriteReturnsToAssign lhs body of
        Just rewritten ->
          let
            allDecls = allDeclaredInStmts rewritten
          in
            if not (Set.member lhsId allDecls) then
              let
                sp = spliceBody acc rewritten
              in
                { decls: sp.decls, used: sp.used, out: acc.out <> sp.body }
            else
              acc { out = Array.snoc acc.out stmt }
        Nothing ->
          acc { out = Array.snoc acc.out stmt }
    JsExprStmt (JsCall (JsArrow [] body) []) ->
      case stripVoidReturn body of
        Just stripped ->
          let
            sp = spliceBody acc stripped
          in
            { decls: sp.decls, used: sp.used, out: acc.out <> sp.body }
        Nothing ->
          acc { out = Array.snoc acc.out stmt }
    JsConst bs
      | [ Tuple id (JsCall (JsArrow [] body) []) ] <- NonEmptyArray.toArray bs
      , Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
      , not (hasReturnInStmts init) ->
          let
            forbidden = Set.insert id acc.decls
            used0 = Set.insert id acc.used
            res = renameCollidingInitAndExpr forbidden used0 init retExpr
            newDecls = declaredInStmts res.init
          in
            { decls: Set.union acc.decls newDecls
            , used: Set.union used0 (allDeclaredInStmts res.init)
            , out: acc.out <> res.init <> [ JsConst (NonEmptyArray.singleton (Tuple id res.expr)) ]
            }
    JsConst bs
      | [ Tuple id (JsBinary op (JsCall (JsArrow [] body) []) rhs) ] <- NonEmptyArray.toArray bs
      , Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
      , not (hasReturnInStmts init)
      , isPureExpr rhs ->
          let
            forbidden = Set.insert id (Set.union acc.decls (localRefsInExpr rhs))
            used0 = Set.insert id (Set.union acc.used (localRefsInExpr rhs))
            res = renameCollidingInitAndExpr forbidden used0 init retExpr
            newDecls = declaredInStmts res.init
          in
            { decls: Set.union acc.decls newDecls
            , used: Set.union used0 (allDeclaredInStmts res.init)
            , out: acc.out <> res.init
                <> [ JsConst (NonEmptyArray.singleton (Tuple id (JsBinary op res.expr rhs))) ]
            }
    JsConst bs
      | [ Tuple id (JsBinary op lhs (JsCall (JsArrow [] body) [])) ] <- NonEmptyArray.toArray bs
      , op /= JsAnd && op /= JsOr
      , Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
      , not (hasReturnInStmts init)
      , isPureExpr lhs ->
          let
            forbidden = Set.insert id (Set.union acc.decls (localRefsInExpr lhs))
            used0 = Set.insert id (Set.union acc.used (localRefsInExpr lhs))
            res = renameCollidingInitAndExpr forbidden used0 init retExpr
            newDecls = declaredInStmts res.init
          in
            { decls: Set.union acc.decls newDecls
            , used: Set.union used0 (allDeclaredInStmts res.init)
            , out: acc.out <> res.init
                <> [ JsConst (NonEmptyArray.singleton (Tuple id (JsBinary op lhs res.expr))) ]
            }
    _ ->
      acc { out = Array.snoc acc.out stmt }

-- | Inline `const fn = (p1, ...) => { <non-recursive body> }; return fn(a1, ...);`
-- | when `fn` is defined immediately before its sole tail call (typical result
-- | after TCO converts a local `go` into a `while (true)` loop).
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
        , Just argExprs <- extractPlainArgs args
        , Array.length params == Array.length argExprs ->
            let
              prefix = Array.take (n - 2) stmts
              argRefs = foldl (\s e -> Set.union s (localRefsInExpr e)) Set.empty argExprs
              outerDecls = Set.union (declaredInStmts prefix) argRefs
              outerUsed = Set.unions
                [ outerDecls
                , allDeclaredInStmts prefix
                , localRefsInStmts prefix
                , allDeclaredInStmts body
                , localRefsInStmts body
                , Set.fromFoldable params
                ]
              bound = bindParams outerDecls outerUsed params argExprs body
            in
              prefix <> bound
      _, _ -> stmts
  where
  extractPlainArgs elems =
    let
      vals = Array.mapMaybe
        ( case _ of
            JsArrayVal e -> Just e
            JsArraySpread _ -> Nothing
        )
        elems
    in
      if Array.length vals == Array.length elems then Just vals else Nothing

  bindParams decls0 used0 params argExprs body0 =
    let
      step acc (Tuple p arg) =
        if not (Set.member p acc.decls) then
          { decls: Set.insert p acc.decls
          , used: Set.insert p acc.used
          , binds: Array.snoc acc.binds (JsConst (NonEmptyArray.singleton (Tuple p arg)))
          , body: acc.body
          }
        else
          let
            p' = pickFresh acc.used p
          in
            { decls: Set.insert p' acc.decls
            , used: Set.insert p' acc.used
            , binds: Array.snoc acc.binds (JsConst (NonEmptyArray.singleton (Tuple p' arg)))
            , body: substStmts p (JsVar (Qualified Nothing p')) acc.body
            }
      paramRes = foldl step { decls: decls0, used: used0, binds: [], body: body0 }
        (Array.zip params argExprs)
      body' = renameCollidingDecls paramRes.decls paramRes.used paramRes.body
    in
      paramRes.binds <> body'

renameCollidingDecls :: Set JsIdent -> Set JsIdent -> Array JsStmt -> Array JsStmt
renameCollidingDecls forbidden used0 body0 =
  let
    collisions = Array.fromFoldable (Set.intersection forbidden (declaredInStmts body0))
    initUsed = Set.union used0 (Set.union (allDeclaredInStmts body0) (localRefsInStmts body0))
  in
    if Array.null collisions then body0
    else
      ( foldl
          ( \acc oldId ->
              let
                newId = pickFresh acc.used oldId
              in
                { used: Set.insert newId acc.used
                , body: renameTopDecl oldId newId acc.body
                }
          )
          { used: initUsed, body: body0 }
          collisions
      ).body

renameCollidingInitAndExpr
  :: Set JsIdent
  -> Set JsIdent
  -> Array JsStmt
  -> JsExpr
  -> { init :: Array JsStmt, expr :: JsExpr }
renameCollidingInitAndExpr forbidden used0 init0 expr0 =
  let
    collisions = Array.fromFoldable (Set.intersection forbidden (declaredInStmts init0))
    initUsed = Set.unions
      [ used0
      , allDeclaredInStmts init0
      , localRefsInStmts init0
      , localRefsInExpr expr0
      ]
  in
    if Array.null collisions then { init: init0, expr: expr0 }
    else
      let
        res = foldl
          ( \acc oldId ->
              let
                newId = pickFresh acc.used oldId
              in
                { used: Set.insert newId acc.used
                , init: renameTopDecl oldId newId acc.init
                , expr: substExpr oldId (JsVar (Qualified Nothing newId)) acc.expr
                }
          )
          { used: initUsed, init: init0, expr: expr0 }
          collisions
      in
        { init: res.init, expr: res.expr }

pickFresh :: Set JsIdent -> JsIdent -> JsIdent
pickFresh used base = go 0
  where
  prefix = identToString base <> "$i"
  go n =
    let
      cand = JsGenIdent (prefix <> show n)
    in
      if Set.member cand used then go (n + 1) else cand

-- | Rename a top-level `const`/`let` binder `oldId` -> `newId` in a block and
-- | all non-shadowed references following its declaration.
renameTopDecl :: JsIdent -> JsIdent -> Array JsStmt -> Array JsStmt
renameTopDecl oldId newId = go 0 []
  where
  repl = JsVar (Qualified Nothing newId)

  go ix acc stmts = case Array.index stmts ix of
    Nothing -> acc
    Just stmt -> case stmt of
      JsConst bs | Array.any (\(Tuple id _) -> id == oldId) (NonEmptyArray.toArray bs) ->
        let
          rewritten = foldl
            ( \a (Tuple id e) ->
                let
                  e' = if a.seen then substExpr oldId repl e else e
                  id' = if id == oldId then newId else id
                in
                  { seen: a.seen || id == oldId, items: Array.snoc a.items (Tuple id' e') }
            )
            { seen: false, items: [] }
            (NonEmptyArray.toArray bs)
          stmt' = case NonEmptyArray.fromArray rewritten.items of
            Just ne -> JsConst ne
            Nothing -> stmt
          tail' = substStmts oldId repl (Array.drop (ix + 1) stmts)
        in
          Array.snoc acc stmt' <> tail'
      JsLet bs | Array.any (\(Tuple id _) -> id == oldId) (NonEmptyArray.toArray bs) ->
        let
          rewritten = foldl
            ( \a (Tuple id mb) ->
                let
                  mb' = if a.seen then map (substExpr oldId repl) mb else mb
                  id' = if id == oldId then newId else id
                in
                  { seen: a.seen || id == oldId, items: Array.snoc a.items (Tuple id' mb') }
            )
            { seen: false, items: [] }
            (NonEmptyArray.toArray bs)
          stmt' = case NonEmptyArray.fromArray rewritten.items of
            Just ne -> JsLet ne
            Nothing -> stmt
          tail' = substStmts oldId repl (Array.drop (ix + 1) stmts)
        in
          Array.snoc acc stmt' <> tail'
      _ -> go (ix + 1) (Array.snoc acc stmt) stmts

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
