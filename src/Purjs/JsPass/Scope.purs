-- | Shared lexical-scope analysis and capture-avoiding alpha-renaming helpers
-- | for `Purjs.JsPass` transformations (`IifeSimplify`, `BetaReduce`,
-- | `MaybeDeforest`, `ProductDeforest`).
module Purjs.JsPass.Scope
  ( allBoundInStmts
  , allBoundInExpr
  , allDeclaredInStmts
  , disjointRenderedNames
  , pickFresh
  , renameTopDecl
  , renameCollidingDecls
  , renameCollidingInitAndExpr
  , spliceBranchClean
  ) where

import Prelude

import Data.Array as Array
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..), maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..), fst)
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
    JsLabeled _ b -> Set.union acc (allDeclaredInStmts b)
    JsSwitch _ cases def ->
      Set.unions
        [ acc
        , foldl (\s (Tuple _ b) -> Set.union s (allDeclaredInStmts b)) Set.empty cases
        , allDeclaredInStmts def
        ]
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
    JsLabeled _ b -> Set.union acc (allBoundInStmts b)
    JsSwitch scrut cases def ->
      Set.unions
        [ acc
        , allBoundInExpr scrut
        , foldl (\s (Tuple k b) -> Set.union s (Set.union (allBoundInExpr k) (allBoundInStmts b)))
            Set.empty
            cases
        , allBoundInStmts def
        ]
    JsBreakLabel _ -> acc

-- | Collect every identifier declared or bound inside `expr` (including arrows).
allBoundInExpr :: JsExpr -> Set JsIdent
allBoundInExpr = case _ of
  JsRuntimeCall _ args -> foldl (\s e -> Set.union s (allBoundInExpr e)) Set.empty args
  JsIntrinsic _ args -> foldl (\s e -> Set.union s (allBoundInExpr e)) Set.empty args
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
  usedNames = Set.map identToString used
  go n =
    let
      cand = if n == 0 then base else base <> "$" <> show n
    in
      if Set.member cand usedNames then go (n + 1) else JsGenIdent cand

pickFreshSuffixed :: Set JsIdent -> JsIdent -> JsIdent
pickFreshSuffixed used base = go 0
  where
  usedNames = Set.map identToString used
  prefix = identToString base <> "$i"
  go n =
    let
      cand = prefix <> show n
    in
      if Set.member cand usedNames then go (n + 1) else JsGenIdent cand

-- | True when two identifier sets share no rendered JavaScript name.
disjointRenderedNames :: Set JsIdent -> Set JsIdent -> Boolean
disjointRenderedNames a b =
  Set.isEmpty (Set.intersection (Set.map identToString a) (Set.map identToString b))

-- | Alpha-rename any top-level declarations in `branch` that collide with
-- | `extraForb` (such as enclosing arrow parameters or loop guards) or with
-- | sibling declarations/references in `before` and `after` when splicing
-- | `branch` into an enclosing block.
spliceBranchClean
  :: Set JsIdent -> Array JsStmt -> Array JsStmt -> Array JsStmt -> Array JsStmt
spliceBranchClean extraForb before branch after =
  if Set.isEmpty (declaredInStmts branch) then branch
  else
    let
      forbidden = Set.unions
        [ extraForb
        , declaredInStmts before
        , localRefsInStmts before
        , declaredInStmts after
        , localRefsInStmts after
        ]
      used = Set.unions [ forbidden, allBoundInStmts before, allBoundInStmts after ]
    in
      renameCollidingDecls forbidden used branch

-- | Alpha-rename any top-level declaration in `body0` that collides with `forbidden`.
renameCollidingDecls :: Set JsIdent -> Set JsIdent -> Array JsStmt -> Array JsStmt
renameCollidingDecls forbidden used0 body0 =
  let
    forbiddenNames = Set.map identToString forbidden
    collisions = Array.filter
      (\id -> Set.member (identToString id) forbiddenNames)
      (Array.fromFoldable (declaredInStmts body0))
    initUsed = Set.unions [ forbidden, used0, allBoundInStmts body0, localRefsInStmts body0 ]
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
    forbiddenNames = Set.map identToString forbidden
    collisions = Array.filter
      (\id -> Set.member (identToString id) forbiddenNames)
      (Array.fromFoldable (declaredInStmts init0))
    initUsed = Set.unions
      [ forbidden
      , used0
      , allBoundInStmts init0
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
-- | all non-shadowed references throughout the block (including earlier
-- | closures and its own RHS, matching JavaScript block-level lexical scoping).
renameTopDecl :: JsIdent -> JsIdent -> Array JsStmt -> Array JsStmt
renameTopDecl oldId newId = map rwStmt
  where
  repl = JsVar (Qualified Nothing newId)

  rwStmt = case _ of
    JsConst bs ->
      JsConst $ map
        (\(Tuple id e) -> Tuple (if id == oldId then newId else id) (substExpr oldId repl e))
        bs
    JsLet bs ->
      JsLet $ map
        ( \(Tuple id mb) ->
            Tuple (if id == oldId then newId else id) (map (substExpr oldId repl) mb)
        )
        bs
    JsExprStmt e -> JsExprStmt (substExpr oldId repl e)
    JsReturn mb -> JsReturn (map (substExpr oldId repl) mb)
    JsIf c t f ->
      JsIf (substExpr oldId repl c) (substStmts oldId repl t) (substStmts oldId repl f)
    JsWhile c b ->
      JsWhile (substExpr oldId repl c) (substStmts oldId repl b)
    JsFor r ->
      let
        initE' = substExpr oldId repl r.initExpr
        endId' = map (\(Tuple id e) -> Tuple id (substExpr oldId repl e)) r.endIdent
        shadowed = r.initIdent == oldId || (map fst r.endIdent == Just oldId)
      in
        if shadowed then JsFor r { initExpr = initE', endIdent = endId' }
        else JsFor r
          { initExpr = initE'
          , endIdent = endId'
          , cond = substExpr oldId repl r.cond
          , step = substExpr oldId repl r.step
          , body = substStmts oldId repl r.body
          }
    JsForIn r ->
      let
        objE' = substExpr oldId repl r.objExpr
        body' = if r.keyIdent == oldId then r.body else substStmts oldId repl r.body
      in
        JsForIn r { objExpr = objE', body = body' }
    JsContinue -> JsContinue
    JsBreak -> JsBreak
    JsLabeled l b -> JsLabeled l (substStmts oldId repl b)
    JsSwitch scrut cases def ->
      JsSwitch (substExpr oldId repl scrut)
        (map (\(Tuple k b) -> Tuple (substExpr oldId repl k) (substStmts oldId repl b)) cases)
        (substStmts oldId repl def)
    JsBreakLabel l -> JsBreakLabel l
