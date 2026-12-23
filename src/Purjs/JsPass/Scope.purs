-- | Shared lexical-scope analysis and capture-avoiding alpha-renaming helpers
-- | for `Purjs.JsPass` transformations (`IifeSimplify`, `BetaReduce`,
-- | `MaybeDeforest`, `ProductDeforest`).
module Purjs.JsPass.Scope
  ( allBoundInStmts
  , allBoundInExpr
  , allDeclaredInStmts
  , pickFresh
  , renameTopDecl
  , renameCollidingDecls
  , renameCollidingInitAndExpr
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..), maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsObjElem(..)
  , JsStmt(..)
  , identToString
  )
import Purjs.JsPass.AstUtil
  ( declaredInStmts
  , localRefsInExpr
  , localRefsInStmts
  , substExpr
  , substStmts
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

-- | Collect all `const`/`let`/loop identifiers declared in `stmts` (not entering arrows).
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

-- | Collect every identifier declared or bound anywhere in `stmts`, including
-- | nested control-flow blocks and inner arrow parameters/bodies.
allBoundInStmts :: Array JsStmt -> Set JsIdent
allBoundInStmts = foldl step Set.empty
  where
  step acc = case _ of
    JsConst bs ->
      foldl (\s (Tuple id e) -> Set.insert id (Set.union s (allBoundInExpr e))) acc bs
    JsLet bs ->
      foldl (\s (Tuple id mb) -> Set.insert id (Set.union s (maybe Set.empty allBoundInExpr mb)))
        acc
        bs
    JsExprStmt e -> Set.union acc (allBoundInExpr e)
    JsReturn mb -> Set.union acc (maybe Set.empty allBoundInExpr mb)
    JsIf c t f ->
      Set.unions [ acc, allBoundInExpr c, allBoundInStmts t, allBoundInStmts f ]
    JsWhile c b -> Set.unions [ acc, allBoundInExpr c, allBoundInStmts b ]
    JsFor r ->
      Set.unions
        [ acc
        , Set.singleton r.initIdent
        , allBoundInExpr r.initExpr
        , maybe Set.empty (\(Tuple id e) -> Set.insert id (allBoundInExpr e)) r.endIdent
        , allBoundInExpr r.cond
        , allBoundInExpr r.step
        , allBoundInStmts r.body
        ]
    JsForIn r ->
      Set.unions [ acc, Set.singleton r.keyIdent, allBoundInExpr r.objExpr, allBoundInStmts r.body ]
    JsContinue -> acc
    JsBreak -> acc

-- | Collect every identifier declared or bound inside `expr` (including arrows).
allBoundInExpr :: JsExpr -> Set JsIdent
allBoundInExpr = case _ of
  JsRuntimeCall _ args -> foldl (\s e -> Set.union s (allBoundInExpr e)) Set.empty args
  JsArray elems -> foldl (\s el -> Set.union s (boundArr el)) Set.empty elems
  JsObject elems -> foldl (\s el -> Set.union s (boundObj el)) Set.empty elems
  JsProp e _ -> allBoundInExpr e
  JsIndex a b -> Set.union (allBoundInExpr a) (allBoundInExpr b)
  JsCall fn args -> foldl (\s el -> Set.union s (boundArr el)) (allBoundInExpr fn) args
  JsNew fn args -> foldl (\s el -> Set.union s (boundArr el)) (allBoundInExpr fn) args
  JsArrow params body -> Set.union (Set.fromFoldable params) (allBoundInStmts body)
  JsUnary _ e -> allBoundInExpr e
  JsBinary _ a b -> Set.union (allBoundInExpr a) (allBoundInExpr b)
  JsTernary c t f -> Set.unions [ allBoundInExpr c, allBoundInExpr t, allBoundInExpr f ]
  JsAssign a b -> Set.union (allBoundInExpr a) (allBoundInExpr b)
  JsSeq es -> foldl (\s e -> Set.union s (allBoundInExpr e)) Set.empty es
  JsPure e -> allBoundInExpr e
  JsComment _ e -> allBoundInExpr e
  _ -> Set.empty
  where
  boundArr = case _ of
    JsArrayVal e -> allBoundInExpr e
    JsArraySpread e -> allBoundInExpr e

  boundObj = case _ of
    JsObjProp _ e -> allBoundInExpr e
    JsObjSpread e -> allBoundInExpr e

pickFresh :: Set JsIdent -> String -> JsIdent
pickFresh used base = go 0
  where
  go n =
    let
      cand = JsGenIdent (if n == 0 then base else base <> "$" <> show n)
    in
      if Set.member cand used then go (n + 1) else cand

pickFreshSuffixed :: Set JsIdent -> JsIdent -> JsIdent
pickFreshSuffixed used base = go 0
  where
  prefix = identToString base <> "$i"
  go n =
    let
      cand = JsGenIdent (prefix <> show n)
    in
      if Set.member cand used then go (n + 1) else cand

-- | Alpha-rename any top-level declaration in `body0` that collides with `forbidden`.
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
                newId = pickFreshSuffixed acc.used oldId
              in
                { used: Set.insert newId acc.used
                , body: renameTopDecl oldId newId acc.body
                }
          )
          { used: initUsed, body: body0 }
          collisions
      ).body

-- | Alpha-rename colliding top-level declarations in `init0` and update `expr0`.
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
                newId = pickFreshSuffixed acc.used oldId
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
