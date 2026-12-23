-- | General TCO and `while (true)` record accumulator scalarization.
-- | Scalarizes non-escaping closed-shape record loop variables (including
-- | nested records across fixed-point iterations) into flat loop-local `let`
-- | variables, reconstructing the record only on loop exit.
-- | Eliminates heap allocations inside record-update and state-accumulator loops
-- | while preserving aliasing and simultaneous-update semantics.
module Purjs.JsPass.TcoRecordOpt
  ( run
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all, foldl)
import Data.FunctorWithIndex (mapWithIndex)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, maybe)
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
import Purjs.JsAst.Names (isCtorHelperName)
import Purjs.JsPass.AstUtil
  ( countLocalRefsStmts
  , isSimpleAtom
  , localRefsInExpr
  , mapBlocksBottomUp
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

run :: Array JsStmt -> Array JsStmt
run = mapBlocksBottomUp false (iterateFix 8)

iterateFix :: Int -> Array JsStmt -> Array JsStmt
iterateFix remaining stmts
  | remaining <= 0 = stmts
  | otherwise =
      let
        res = rewriteBlockOnce stmts
      in
        if res.changed then iterateFix (remaining - 1) res.stmts
        else res.stmts

rewriteBlockOnce :: Array JsStmt -> { changed :: Boolean, stmts :: Array JsStmt }
rewriteBlockOnce stmts = go 0 false []
  where
  len = Array.length stmts

  go ix changed acc
    | ix >= len = { changed, stmts: acc }
    | otherwise = case Array.index stmts ix, Array.index stmts (ix + 1) of
        Just (JsLet bindings), Just (JsWhile (JsBool true) body) ->
          let
            rest = Array.drop (ix + 2) stmts
          in
            case scalarizeLoop (NonEmptyArray.toArray bindings) body rest of
              Just rewritten ->
                go (ix + 2) true (acc <> rewritten)
              Nothing ->
                go (ix + 1) changed (Array.snoc acc (JsLet bindings))
        Just s, _ ->
          go (ix + 1) changed (Array.snoc acc s)
        Nothing, _ ->
          { changed, stmts: acc }

data ShapeKind
  = ShapeObject (Array String)
  | ShapeProduct JsExpr Int

derive instance Eq ShapeKind

shapeKeys :: ShapeKind -> Array String
shapeKeys = case _ of
  ShapeObject ks -> ks
  ShapeProduct _ arity -> map (\i -> "_" <> show i) (Array.range 1 arity)

type ScalarPlan =
  { accId :: JsIdent
  , aliasId :: Maybe JsIdent
  , initExpr :: JsExpr
  , shape :: ShapeKind
  , keys :: Array String
  , fieldVars :: Map String JsIdent
  , fieldVarList :: Array (Tuple String JsIdent)
  }

scalarizeLoop
  :: Array (Tuple JsIdent (Maybe JsExpr))
  -> Array JsStmt
  -> Array JsStmt
  -> Maybe (Array JsStmt)
scalarizeLoop bindings body rest = do
  plan <- findFirstPlan bindings
  let
    -- Build pre-init statements (if initExpr is non-atomic and not an object literal)
    -- and replacement let bindings for `plan.accId`.
    initSetup = buildInitSetup plan
    newBindings = Array.concatMap
      ( \b@(Tuple id _) ->
          if id == plan.accId then initSetup.letBindings
          else [ b ]
      )
      bindings
    bodyNoAlias = case plan.aliasId of
      Nothing -> body
      Just alias -> removeHeadAlias alias body
    bodyRewritten = (rewriteLoopStmts plan 0 bodyNoAlias).stmts
  newLet <- NonEmptyArray.fromArray newBindings
  Just (initSetup.prefix <> [ JsLet newLet, JsWhile (JsBool true) bodyRewritten ])
  where
  findFirstPlan bs = case Array.uncons bs of
    Nothing -> Nothing
    Just { head, tail } -> case analyzeCandidate head of
      Just plan -> Just plan
      Nothing -> findFirstPlan tail

  analyzeCandidate (Tuple accId mbInit) = do
    initExpr <- mbInit
    -- Must not be referenced after the while loop.
    if countLocalRefsStmts accId rest > 0 then Nothing
    else do
      let aliasId = findHeadAlias accId body
      let
        checkBody = case aliasId of
          Nothing -> body
          Just alias -> removeHeadAlias alias body
      let
        targets = case aliasId of
          Nothing -> Set.singleton accId
          Just alias -> Set.fromFoldable [ accId, alias ]
      shape <- collectConsistentShape accId targets checkBody
      let keys = shapeKeys shape
      let keySet = Set.fromFoldable keys
      if
        not (atMostOneAssignPerPath accId checkBody)
          || not (noAliasReadAfterAssign accId aliasId checkBody)
          || not (verifySafeUsage accId targets keySet checkBody) then
        Nothing
      else do
        let
          base = identToString accId
          fieldVarList = mapWithIndex
            (\ix k -> Tuple k (JsGenIdent (base <> "$f" <> show ix)))
            keys
          fieldVars = Map.fromFoldable fieldVarList
        Just { accId, aliasId, initExpr, shape, keys, fieldVars, fieldVarList }

findHeadAlias :: JsIdent -> Array JsStmt -> Maybe JsIdent
findHeadAlias accId body = case Array.head body of
  Just (JsConst bs) ->
    Array.findMap
      ( \(Tuple id e) -> case e of
          JsVar (Qualified Nothing src) | src == accId -> Just id
          _ -> Nothing
      )
      (NonEmptyArray.toArray bs)
  _ -> Nothing

removeHeadAlias :: JsIdent -> Array JsStmt -> Array JsStmt
removeHeadAlias alias body = case Array.uncons body of
  Just { head: JsConst bs, tail } ->
    let
      kept = Array.filter (\(Tuple id _) -> id /= alias) (NonEmptyArray.toArray bs)
    in
      case NonEmptyArray.fromArray kept of
        Nothing -> tail
        Just bs' -> Array.cons (JsConst bs') tail
  _ -> body

-- | Collect all `JsAssign (JsVar accId) rhs` in `stmts`, requiring >= 1
-- | non-identity assignment and that every non-identity RHS has the exact same
-- | closed `ShapeObject` or untagged `ShapeProduct` shape (1..32 fields).
-- | Identity updates (`accId = accId` or `accId = aliasId`) are allowed.
collectConsistentShape :: JsIdent -> Set JsIdent -> Array JsStmt -> Maybe ShapeKind
collectConsistentShape accId targets stmts =
  case gather stmts of
    Nothing -> Nothing
    Just shapes -> case Array.uncons shapes of
      Nothing -> Nothing
      Just { head, tail } ->
        let
          ks = shapeKeys head
        in
          if Array.null ks || Array.length ks > 32 then Nothing
          else if all (_ == head) tail then Just head
          else Nothing
  where
  gather :: Array JsStmt -> Maybe (Array ShapeKind)
  gather = foldl
    ( \acc s -> do
        a <- acc
        b <- gatherStmt s
        Just (a <> b)
    )
    (Just [])

  gatherStmt = case _ of
    JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) rhs) | id == accId ->
      collectRhsShapes targets rhs
    JsIf _ t f -> do
      a <- gather t
      b <- gather f
      Just (a <> b)
    JsWhile _ b -> gather b
    JsFor r -> gather r.body
    JsForIn r -> gather r.body
    _ -> Just []

collectRhsShapes :: Set JsIdent -> JsExpr -> Maybe (Array ShapeKind)
collectRhsShapes targets = go
  where
  go = case _ of
    JsVar (Qualified Nothing src) | Set.member src targets -> Just []
    JsTernary _ t f -> do
      a <- go t
      b <- go f
      Just (a <> b)
    rhs -> do
      sh <- extractShapeKind rhs
      Just [ sh ]

-- | Ensure `accId` is assigned at most once along any execution path in a
-- | single loop iteration (so `acc = alias` is guaranteed to be a no-op).
atMostOneAssignPerPath :: JsIdent -> Array JsStmt -> Boolean
atMostOneAssignPerPath accId = goBlock
  where
  goBlock stmts =
    let
      step acc s =
        if not acc.ok then acc
        else if not (stmtValid s) then { ok: false, assigned: true }
        else if stmtAssigns s then
          if acc.assigned then { ok: false, assigned: true }
          else case s of
            JsIf _ t [] | endsWithTransfer t -> { ok: true, assigned: false }
            _ -> { ok: true, assigned: true }
        else acc
    in
      (foldl step { ok: true, assigned: false } stmts).ok

  endsWithTransfer ss = case Array.last ss of
    Just (JsReturn _) -> true
    Just JsContinue -> true
    Just JsBreak -> true
    Just (JsIf _ t f) -> not (Array.null f) && endsWithTransfer t && endsWithTransfer f
    _ -> false

  stmtValid = case _ of
    JsIf _ t f -> goBlock t && goBlock f
    JsWhile _ b -> not (blockAssigns b)
    JsFor r -> not (blockAssigns r.body)
    JsForIn r -> not (blockAssigns r.body)
    _ -> true

  blockAssigns bs = Array.any stmtAssigns bs

  stmtAssigns = case _ of
    JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) _) | id == accId -> true
    JsIf _ t f -> blockAssigns t || blockAssigns f
    JsWhile _ b -> blockAssigns b
    JsFor r -> blockAssigns r.body
    JsForIn r -> blockAssigns r.body
    _ -> false

-- | Ensure `aliasId` (the snapshot of `accId` taken at loop head) is NEVER
-- | read in any statement that can execute after `accId` has been reassigned
-- | (e.g. a later tail-call argument update `loop$a3 = f(oldAlias, newVal)`
-- | emitted after `loop$a2 = newVal`).
noAliasReadAfterAssign :: JsIdent -> Maybe JsIdent -> Array JsStmt -> Boolean
noAliasReadAfterAssign _ Nothing _ = true
noAliasReadAfterAssign accId (Just aliasId) body = (goBlock false body).ok
  where
  goBlock assigned0 = foldl step { ok: true, assigned: assigned0 }

  step acc s
    | not acc.ok = acc
    | otherwise =
        let
          readViolation = acc.assigned && countLocalRefsStmts aliasId [ s ] > 0
        in
          if readViolation then { ok: false, assigned: true }
          else case s of
            JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) _) | id == accId ->
              { ok: true, assigned: true }
            JsIf _ t f ->
              let
                rt = goBlock acc.assigned t
                rf = goBlock acc.assigned f
                tFallsThrough = not (endsWithTransfer t)
                fFallsThrough = Array.null f || not (endsWithTransfer f)
                nextAssigned =
                  acc.assigned
                    || (rt.assigned && tFallsThrough)
                    || (rf.assigned && fFallsThrough)
              in
                { ok: rt.ok && rf.ok, assigned: nextAssigned }
            JsWhile _ b ->
              let
                rb = goBlock acc.assigned b
                -- If the inner loop assigns `accId`, subsequent iterations could
                -- read `aliasId` after the assignment.
                okLoop = rb.ok && (not rb.assigned || countLocalRefsStmts aliasId b == 0)
              in
                { ok: okLoop, assigned: acc.assigned || rb.assigned }
            JsFor r ->
              let
                rb = goBlock acc.assigned r.body
                okLoop = rb.ok && (not rb.assigned || countLocalRefsStmts aliasId r.body == 0)
              in
                { ok: okLoop, assigned: acc.assigned || rb.assigned }
            JsForIn r ->
              let
                rb = goBlock acc.assigned r.body
                okLoop = rb.ok && (not rb.assigned || countLocalRefsStmts aliasId r.body == 0)
              in
                { ok: okLoop, assigned: acc.assigned || rb.assigned }
            _ -> acc

  endsWithTransfer ss = case Array.last ss of
    Just (JsReturn _) -> true
    Just JsContinue -> true
    Just JsBreak -> true
    Just (JsIf _ t f) -> not (Array.null f) && endsWithTransfer t && endsWithTransfer f
    _ -> false

extractShapeKind :: JsExpr -> Maybe ShapeKind
extractShapeKind = case _ of
  JsObject elems ->
    let
      props = Array.mapMaybe
        ( case _ of
            JsObjProp k _ -> Just k
            JsObjSpread _ -> Nothing
        )
        elems
    in
      if Array.length props == Array.length elems then
        let
          sorted = Array.sort props
        in
          if Array.length (Array.nub sorted) == Array.length sorted then Just (ShapeObject sorted)
          else Nothing
      else Nothing
  JsCall ctorFn@(JsVar (Qualified _ (JsGenIdent ctorName))) args
    | isCtorHelperName ctorName
    , not (Array.null args) ->
        let
          vals = Array.mapMaybe
            ( case _ of
                JsArrayVal e -> Just e
                JsArraySpread _ -> Nothing
            )
            args
        in
          if Array.length vals /= Array.length args then Nothing
          else case Array.head vals of
            Just (JsComment _ (JsInt _)) -> Nothing
            _ -> Just (ShapeProduct ctorFn (Array.length vals))
  _ -> Nothing

extractShapeFieldMap :: ShapeKind -> JsExpr -> Maybe (Map String JsExpr)
extractShapeFieldMap shape expr = case shape, expr of
  ShapeObject _, JsObject elems ->
    let
      pairs = Array.mapMaybe
        ( case _ of
            JsObjProp k e -> Just (Tuple k e)
            JsObjSpread _ -> Nothing
        )
        elems
    in
      if Array.length pairs == Array.length elems then Just (Map.fromFoldable pairs)
      else Nothing
  ShapeProduct expectedFn arity, JsCall ctorFn args
    | ctorFn == expectedFn && Array.length args == arity ->
        let
          vals = Array.mapMaybe
            ( case _ of
                JsArrayVal e -> Just e
                JsArraySpread _ -> Nothing
            )
            args
        in
          if Array.length vals == arity then
            Just (Map.fromFoldable (mapWithIndex (\i e -> Tuple ("_" <> show (i + 1)) e) vals))
          else Nothing
  _, _ -> Nothing

-- | Verify that `targets` (`accId` and optional `aliasId`) NEVER escape, are
-- | NEVER captured by any `JsArrow`, are NEVER mutated on properties, and only
-- | appear as:
-- |   - `JsExprStmt (JsAssign accId (JsObject ...))` (checked by `collectConsistentUpdateKeys`)
-- |   - `JsReturn (Just (JsVar target))`
-- |   - `JsProp (JsVar target) k` where `k ∈ keySet`
verifySafeUsage :: JsIdent -> Set JsIdent -> Set String -> Array JsStmt -> Boolean
verifySafeUsage accId targets keySet = all checkStmt
  where
  checkStmt = case _ of
    JsConst bs -> all (\(Tuple _ e) -> checkExpr e) bs
    JsLet bs -> all (\(Tuple _ mb) -> maybe true checkExpr mb) bs
    JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) rhs) | id == accId ->
      checkAssignRhs rhs
    JsExprStmt e -> checkExpr e
    JsReturn Nothing -> true
    JsReturn (Just e) -> checkReturnExpr e
    JsIf c t f -> checkExpr c && all checkStmt t && all checkStmt f
    JsWhile c b -> checkExpr c && all checkStmt b
    JsFor r ->
      checkExpr r.initExpr
        && maybe true (\(Tuple _ e) -> checkExpr e) r.endIdent
        && checkExpr r.cond
        && checkExpr r.step
        && all checkStmt r.body
    JsForIn r ->
      checkExpr r.objExpr && (Set.member r.keyIdent targets || all checkStmt r.body)
    JsContinue -> true
    JsBreak -> true

  checkExpr = case _ of
    JsProp (JsVar (Qualified Nothing id)) prop | Set.member id targets ->
      Set.member prop keySet
    JsVar (Qualified Nothing id) | Set.member id targets ->
      false
    -- Reject any mention inside a nested closure (avoids mutable loop-var capture issues).
    JsArrow params body ->
      let
        liveTargets = Set.difference targets (Set.fromFoldable params)
      in
        if Set.isEmpty liveTargets then true
        else all (\t -> countLocalRefsStmts t body == 0) (Array.fromFoldable liveTargets)
    -- Reject property assignment on a target (e.g. `r.k = v`).
    JsAssign (JsProp (JsVar (Qualified Nothing id)) _) _ | Set.member id targets ->
      false
    JsAssign (JsVar (Qualified Nothing id)) _ | Set.member id targets ->
      false
    JsRuntimeCall _ args -> all checkExpr args
    JsArray elems -> all checkArr elems
    JsObject elems -> all checkObj elems
    JsProp e _ -> checkExpr e
    JsIndex a b -> checkExpr a && checkExpr b
    JsCall fn args -> checkExpr fn && all checkArr args
    JsNew fn args -> checkExpr fn && all checkArr args
    JsUnary _ e -> checkExpr e
    JsBinary _ a b -> checkExpr a && checkExpr b
    JsTernary c t f -> checkExpr c && checkExpr t && checkExpr f
    JsAssign a b -> checkExpr a && checkExpr b
    JsSeq es -> all checkExpr es
    JsPure e -> checkExpr e
    JsComment _ e -> checkExpr e
    _ -> true

  checkArr = case _ of
    JsArrayVal e -> checkExpr e
    JsArraySpread e -> checkExpr e

  checkObj = case _ of
    JsObjProp _ e -> checkExpr e
    JsObjSpread e -> checkExpr e

  checkAssignRhs = case _ of
    JsVar (Qualified Nothing src) | Set.member src targets -> true
    JsTernary c t f -> checkExpr c && checkAssignRhs t && checkAssignRhs f
    rhs -> checkExpr rhs

  -- | Inside a `return` expression (executed only on loop exit), bare references
  -- | to `targets` are safe and reconstructed once upon exit (enables multi-level
  -- | nested record scalarization across fixed-point iterations).
  checkReturnExpr = case _ of
    JsVar (Qualified Nothing id) | Set.member id targets -> true
    JsProp (JsVar (Qualified Nothing id)) prop | Set.member id targets ->
      Set.member prop keySet
    JsArrow params body ->
      let
        liveTargets = Set.difference targets (Set.fromFoldable params)
      in
        if Set.isEmpty liveTargets then true
        else all (\t -> countLocalRefsStmts t body == 0) (Array.fromFoldable liveTargets)
    JsRuntimeCall _ args -> all checkReturnExpr args
    JsArray elems -> all checkRetArr elems
    JsObject elems -> all checkRetObj elems
    JsProp e _ -> checkReturnExpr e
    JsIndex a b -> checkReturnExpr a && checkReturnExpr b
    JsCall fn args -> checkReturnExpr fn && all checkRetArr args
    JsNew fn args -> checkReturnExpr fn && all checkRetArr args
    JsUnary _ e -> checkReturnExpr e
    JsBinary _ a b -> checkReturnExpr a && checkReturnExpr b
    JsTernary c t f -> checkReturnExpr c && checkReturnExpr t && checkReturnExpr f
    JsAssign a b -> checkExpr a && checkExpr b
    JsSeq es -> all checkReturnExpr es
    JsPure e -> checkReturnExpr e
    JsComment _ e -> checkReturnExpr e
    _ -> true

  checkRetArr = case _ of
    JsArrayVal e -> checkReturnExpr e
    JsArraySpread e -> checkReturnExpr e

  checkRetObj = case _ of
    JsObjProp _ e -> checkReturnExpr e
    JsObjSpread e -> checkReturnExpr e

buildInitSetup
  :: ScalarPlan
  -> { prefix :: Array JsStmt, letBindings :: Array (Tuple JsIdent (Maybe JsExpr)) }
buildInitSetup plan = case extractShapeFieldMap plan.shape plan.initExpr of
  Just objMap ->
    { prefix: []
    , letBindings: map
        (\(Tuple k fv) -> Tuple fv (Just (fromMaybe JsUndefined (Map.lookup k objMap))))
        plan.fieldVarList
    }
  Nothing ->
    if isSimpleAtom plan.initExpr then
      { prefix: []
      , letBindings: map
          (\(Tuple k fv) -> Tuple fv (Just (JsProp plan.initExpr k)))
          plan.fieldVarList
      }
    else
      let
        initTmp = JsGenIdent (identToString plan.accId <> "$init")
        initVar = JsVar (Qualified Nothing initTmp)
      in
        { prefix: [ JsConst (NonEmptyArray.singleton (Tuple initTmp plan.initExpr)) ]
        , letBindings: map
            (\(Tuple k fv) -> Tuple fv (Just (JsProp initVar k)))
            plan.fieldVarList
        }

rewriteLoopStmts
  :: ScalarPlan -> Int -> Array JsStmt -> { nextTmp :: Int, stmts :: Array JsStmt }
rewriteLoopStmts plan startTmp = foldl step { nextTmp: startTmp, stmts: [] }
  where
  targets = case plan.aliasId of
    Nothing -> Set.singleton plan.accId
    Just alias -> Set.fromFoldable [ plan.accId, alias ]

  reconstructValue = case plan.shape of
    ShapeObject _ ->
      JsObject (map (\(Tuple k fv) -> JsObjProp k (JsVar (Qualified Nothing fv))) plan.fieldVarList)
    ShapeProduct ctorFn _ ->
      JsCall ctorFn
        (map (\(Tuple _ fv) -> JsArrayVal (JsVar (Qualified Nothing fv))) plan.fieldVarList)

  emitAssignRhs nextTmp = case _ of
    JsVar (Qualified Nothing src) | Set.member src targets ->
      { nextTmp, stmts: [] }
    JsTernary c t f ->
      let
        rt = emitAssignRhs nextTmp t
        rf = emitAssignRhs rt.nextTmp f
      in
        { nextTmp: rf.nextTmp
        , stmts: [ JsIf (rwExpr c) rt.stmts rf.stmts ]
        }
    rhs -> case extractShapeFieldMap plan.shape rhs of
      Just objMap ->
        let
          rewrittenFields = Array.mapMaybe
            ( \(Tuple k fv) -> do
                rawVal <- Map.lookup k objMap
                let val = rwExpr rawVal
                if val == JsVar (Qualified Nothing fv) then Nothing
                else Just (Tuple fv val)
            )
            plan.fieldVarList
        in
          emitFieldUpdates plan.accId nextTmp rewrittenFields
      Nothing ->
        { nextTmp
        , stmts: [ JsExprStmt (JsAssign (JsVar (Qualified Nothing plan.accId)) (rwExpr rhs)) ]
        }

  step acc stmt = case stmt of
    JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) rhs) | id == plan.accId ->
      let
        emitted = emitAssignRhs acc.nextTmp rhs
      in
        { nextTmp: emitted.nextTmp, stmts: acc.stmts <> emitted.stmts }
    JsConst bs ->
      acc { stmts = Array.snoc acc.stmts (JsConst (map (\(Tuple id e) -> Tuple id (rwExpr e)) bs)) }
    JsLet bs ->
      acc
        { stmts = Array.snoc acc.stmts
            (JsLet (map (\(Tuple id mb) -> Tuple id (map rwExpr mb)) bs))
        }
    JsExprStmt e ->
      acc { stmts = Array.snoc acc.stmts (JsExprStmt (rwExpr e)) }
    JsReturn mb ->
      acc { stmts = Array.snoc acc.stmts (JsReturn (map rwReturnExpr mb)) }
    JsIf c t f ->
      let
        rt = rewriteLoopStmts plan acc.nextTmp t
        rf = rewriteLoopStmts plan rt.nextTmp f
      in
        { nextTmp: rf.nextTmp
        , stmts: Array.snoc acc.stmts (JsIf (rwExpr c) rt.stmts rf.stmts)
        }
    JsWhile c b ->
      let
        rb = rewriteLoopStmts plan acc.nextTmp b
      in
        { nextTmp: rb.nextTmp
        , stmts: Array.snoc acc.stmts (JsWhile (rwExpr c) rb.stmts)
        }
    JsFor r ->
      let
        rb = rewriteLoopStmts plan acc.nextTmp r.body
      in
        { nextTmp: rb.nextTmp
        , stmts: Array.snoc acc.stmts
            ( JsFor r
                { initExpr = rwExpr r.initExpr
                , endIdent = map (\(Tuple id e) -> Tuple id (rwExpr e)) r.endIdent
                , cond = rwExpr r.cond
                , step = rwExpr r.step
                , body = rb.stmts
                }
            )
        }
    JsForIn r ->
      let
        rb = rewriteLoopStmts plan acc.nextTmp r.body
      in
        { nextTmp: rb.nextTmp
        , stmts: Array.snoc acc.stmts (JsForIn r { objExpr = rwExpr r.objExpr, body = rb.stmts })
        }
    JsContinue -> acc { stmts = Array.snoc acc.stmts JsContinue }
    JsBreak -> acc { stmts = Array.snoc acc.stmts JsBreak }

  rwExpr = case _ of
    JsProp (JsVar (Qualified Nothing id)) prop
      | Set.member id targets
      , Just fv <- Map.lookup prop plan.fieldVars ->
          JsVar (Qualified Nothing fv)
    JsRuntimeCall h args -> JsRuntimeCall h (map rwExpr args)
    JsArray elems -> JsArray (map rwArr elems)
    JsObject elems -> JsObject (map rwObj elems)
    JsProp e p -> JsProp (rwExpr e) p
    JsIndex a b -> JsIndex (rwExpr a) (rwExpr b)
    JsCall fn args -> JsCall (rwExpr fn) (map rwArr args)
    JsNew fn args -> JsNew (rwExpr fn) (map rwArr args)
    JsArrow params body -> JsArrow params body
    JsUnary op e -> JsUnary op (rwExpr e)
    JsBinary op a b -> JsBinary op (rwExpr a) (rwExpr b)
    JsTernary c t f -> JsTernary (rwExpr c) (rwExpr t) (rwExpr f)
    JsAssign a b -> JsAssign (rwExpr a) (rwExpr b)
    JsSeq es -> JsSeq (map rwExpr es)
    JsPure e -> JsPure (rwExpr e)
    JsComment l e -> JsComment l (rwExpr e)
    other -> other

  rwArr = case _ of
    JsArrayVal e -> JsArrayVal (rwExpr e)
    JsArraySpread e -> JsArraySpread (rwExpr e)

  rwObj = case _ of
    JsObjProp k e -> JsObjProp k (rwExpr e)
    JsObjSpread e -> JsObjSpread (rwExpr e)

  rwReturnExpr = case _ of
    JsProp (JsVar (Qualified Nothing id)) prop
      | Set.member id targets
      , Just fv <- Map.lookup prop plan.fieldVars ->
          JsVar (Qualified Nothing fv)
    JsVar (Qualified Nothing id) | Set.member id targets ->
      reconstructValue
    JsRuntimeCall h args -> JsRuntimeCall h (map rwReturnExpr args)
    JsArray elems -> JsArray (map rwRetArr elems)
    JsObject elems -> JsObject (map rwRetObj elems)
    JsProp e p -> JsProp (rwReturnExpr e) p
    JsIndex a b -> JsIndex (rwReturnExpr a) (rwReturnExpr b)
    JsCall fn args -> JsCall (rwReturnExpr fn) (map rwRetArr args)
    JsNew fn args -> JsNew (rwReturnExpr fn) (map rwRetArr args)
    JsArrow params body -> JsArrow params body
    JsUnary op e -> JsUnary op (rwReturnExpr e)
    JsBinary op a b -> JsBinary op (rwReturnExpr a) (rwReturnExpr b)
    JsTernary c t f -> JsTernary (rwReturnExpr c) (rwReturnExpr t) (rwReturnExpr f)
    JsAssign a b -> JsAssign (rwExpr a) (rwExpr b)
    JsSeq es -> JsSeq (map rwReturnExpr es)
    JsPure e -> JsPure (rwReturnExpr e)
    JsComment l e -> JsComment l (rwReturnExpr e)
    other -> other

  rwRetArr = case _ of
    JsArrayVal e -> JsArrayVal (rwReturnExpr e)
    JsArraySpread e -> JsArraySpread (rwReturnExpr e)

  rwRetObj = case _ of
    JsObjProp k e -> JsObjProp k (rwReturnExpr e)
    JsObjSpread e -> JsObjSpread (rwReturnExpr e)

-- | Emit simultaneous field assignments, introducing fresh `const` temporaries
-- | only when a later field expression reads an earlier assigned field variable.
emitFieldUpdates
  :: JsIdent
  -> Int
  -> Array (Tuple JsIdent JsExpr)
  -> { nextTmp :: Int, stmts :: Array JsStmt }
emitFieldUpdates accId startTmp updates =
  if Array.length updates <= 1 || not (hasWriteBeforeRead updates) then
    { nextTmp: startTmp
    , stmts: map (\(Tuple fv e) -> JsExprStmt (JsAssign (JsVar (Qualified Nothing fv)) e)) updates
    }
  else
    let
      base = identToString accId <> "$n"
      staged = foldl
        ( \a (Tuple fv e) ->
            let
              tmp = JsGenIdent (base <> show a.nextTmp)
            in
              { nextTmp: a.nextTmp + 1
              , consts: Array.snoc a.consts (Tuple tmp e)
              , assigns: Array.snoc a.assigns
                  ( JsExprStmt
                      (JsAssign (JsVar (Qualified Nothing fv)) (JsVar (Qualified Nothing tmp)))
                  )
              }
        )
        { nextTmp: startTmp, consts: [], assigns: [] }
        updates
      constStmts = case NonEmptyArray.fromArray staged.consts of
        Nothing -> []
        Just cs -> [ JsConst cs ]
    in
      { nextTmp: staged.nextTmp, stmts: constStmts <> staged.assigns }

hasWriteBeforeRead :: Array (Tuple JsIdent JsExpr) -> Boolean
hasWriteBeforeRead updates = (foldl step { written: Set.empty, conflict: false } updates).conflict
  where
  step acc (Tuple fv e) =
    let
      reads = localRefsInExpr e
      hit = not (Set.isEmpty (Set.intersection acc.written reads))
    in
      { written: Set.insert fv acc.written, conflict: acc.conflict || hit }
