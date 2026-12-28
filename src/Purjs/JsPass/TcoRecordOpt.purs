-- | General TCO and `while (true)` record accumulator scalarization.
-- | Scalarizes non-escaping closed-shape record loop variables (including
-- | nested records across fixed-point iterations) into flat loop-local `let`
-- | variables, reconstructing the record only on loop exit.
-- | Eliminates heap allocations inside record-update and state-accumulator loops
-- | while preserving aliasing and simultaneous-update semantics.
module Purjs.JsPass.TcoRecordOpt
  ( run
  , runOpt
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.FunctorWithIndex (mapWithIndex)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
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
  ( countLocalRefsStmts
  , isSimpleAtom
  , localRefsInExpr
  , mapBlocksBottomUpOpt
  )
import Purjs.JsPass.TcoRecordOpt.Shape
  ( ShapeKind(..)
  , collectConsistentShape
  , emitOpaqueFieldReload
  , extractShapeFieldMap
  , hasBareReturnRef
  , initMatchesShape
  , isAdtShape
  , shapeKeys
  , verifySafeRecordUsage
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

run :: Array JsStmt -> Array JsStmt
run stmts = fromMaybe stmts (runOpt stmts)

runOpt :: Array JsStmt -> Maybe (Array JsStmt)
runOpt stmts = mapBlocksBottomUpOpt false (iterateFixOpt 8 false) stmts

iterateFixOpt :: Int -> Boolean -> Array JsStmt -> Maybe (Array JsStmt)
iterateFixOpt remaining anyChanged stmts
  | remaining <= 0 = if anyChanged then Just stmts else Nothing
  | otherwise =
      let
        res = rewriteBlockOnce stmts
      in
        if res.changed then iterateFixOpt (remaining - 1) true res.stmts
        else if anyChanged then Just stmts
        else Nothing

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
  plan <- findFirstPlan body rest bindings
  let
    -- Build pre-init statements (if initExpr is non-atomic and not an object literal)
    -- and replacement let bindings for `plan.accId`.
    initSetup = buildInitSetup plan
    newBindings = replaceAccBinding plan.accId initSetup.letBindings bindings
    bodyNoAlias = case plan.aliasId of
      Nothing -> body
      Just alias -> removeHeadAlias alias body
    bodyRewritten = (rewriteLoopStmts plan 0 bodyNoAlias).stmts
  newLet <- NonEmptyArray.fromArray newBindings
  Just (initSetup.prefix <> [ JsLet newLet, JsWhile (JsBool true) bodyRewritten ])

replaceAccBinding
  :: JsIdent
  -> Array (Tuple JsIdent (Maybe JsExpr))
  -> Array (Tuple JsIdent (Maybe JsExpr))
  -> Array (Tuple JsIdent (Maybe JsExpr))
replaceAccBinding target replacement =
  Array.concatMap (\b@(Tuple id _) -> if id == target then replacement else [ b ])

findFirstPlan
  :: Array JsStmt
  -> Array JsStmt
  -> Array (Tuple JsIdent (Maybe JsExpr))
  -> Maybe ScalarPlan
findFirstPlan body rest bs = case Array.uncons bs of
  Nothing -> Nothing
  Just { head: Tuple accId mbInit, tail } -> case mbInit of
    Nothing -> findFirstPlan body rest tail
    Just initExpr -> case analyzeCandidate body rest accId initExpr of
      Just plan -> Just plan
      Nothing -> findFirstPlan body rest tail

analyzeCandidate
  :: Array JsStmt
  -> Array JsStmt
  -> JsIdent
  -> JsExpr
  -> Maybe ScalarPlan
analyzeCandidate body rest accId initExpr =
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
        || not (verifySafeRecordUsage (not (isAdtShape shape)) accId targets keySet checkBody)
        ||
          ( isAdtShape shape && not (initMatchesShape shape initExpr) && hasBareReturnRef targets
              checkBody
          ) then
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
    JsLabeled _ b -> goBlock b
    _ -> true

  blockAssigns bs = Array.any stmtAssigns bs

  stmtAssigns = case _ of
    JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) _) | id == accId -> true
    JsIf _ t f -> blockAssigns t || blockAssigns f
    JsWhile _ b -> blockAssigns b
    JsFor r -> blockAssigns r.body
    JsForIn r -> blockAssigns r.body
    JsLabeled _ b -> blockAssigns b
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

planTargets :: ScalarPlan -> Set JsIdent
planTargets plan = case plan.aliasId of
  Nothing -> Set.singleton plan.accId
  Just alias -> Set.fromFoldable [ plan.accId, alias ]

reconstructPlanValue :: ScalarPlan -> JsExpr
reconstructPlanValue plan = case plan.shape of
  ShapeObject _ ->
    JsObject (map (\(Tuple k fv) -> JsObjProp k (JsVar (Qualified Nothing fv))) plan.fieldVarList)
  ShapeProduct ctorFn _ ->
    JsCall ctorFn
      (map (\(Tuple _ fv) -> JsArrayVal (JsVar (Qualified Nothing fv))) plan.fieldVarList)

rwPlanExpr :: ScalarPlan -> Set JsIdent -> Boolean -> JsExpr -> JsExpr
rwPlanExpr plan targets allowBare = go
  where
  go = case _ of
    JsProp (JsVar (Qualified Nothing id)) prop
      | Set.member id targets
      , Just fv <- Map.lookup prop plan.fieldVars ->
          JsVar (Qualified Nothing fv)
    JsVar (Qualified Nothing id)
      | Set.member id targets && allowBare ->
          reconstructPlanValue plan
    JsRuntimeCall h args -> JsRuntimeCall h (map go args)
    JsIntrinsic op args -> JsIntrinsic op (map go args)
    JsArray elems -> JsArray (map (mapArrElem go) elems)
    JsObject elems -> JsObject (map (mapObjElem go) elems)
    JsProp e p -> JsProp (go e) p
    JsIndex a b -> JsIndex (go a) (go b)
    JsCall fn args -> JsCall (go fn) (map (mapArrElem go) args)
    JsNew fn args -> JsNew (go fn) (map (mapArrElem go) args)
    JsArrow params body -> JsArrow params body
    JsUnary op e -> JsUnary op (go e)
    JsBinary op a b -> JsBinary op (go a) (go b)
    JsTernary c t f -> JsTernary (go c) (go t) (go f)
    JsAssign a b -> JsAssign (rwPlanExpr plan targets (not (isAdtShape plan.shape)) a) (go b)
    JsSeq es -> JsSeq (map go es)
    JsPure e -> JsPure (go e)
    JsComment l e -> JsComment l (go e)
    other -> other

emitPlanAssignRhs
  :: ScalarPlan -> Set JsIdent -> Int -> JsExpr -> { nextTmp :: Int, stmts :: Array JsStmt }
emitPlanAssignRhs plan targets = go
  where
  rwExpr = rwPlanExpr plan targets (not (isAdtShape plan.shape))

  go nextTmp = case _ of
    JsVar (Qualified Nothing src) | Set.member src targets ->
      { nextTmp, stmts: [] }
    JsTernary c t f ->
      let
        rt = go nextTmp t
        rf = go rt.nextTmp f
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
        emitOpaqueFieldReload plan.accId nextTmp plan.fieldVarList (rwExpr rhs)

rewriteLoopStmts
  :: ScalarPlan -> Int -> Array JsStmt -> { nextTmp :: Int, stmts :: Array JsStmt }
rewriteLoopStmts plan startTmp = foldl step { nextTmp: startTmp, stmts: [] }
  where
  targets = planTargets plan
  rwExpr = rwPlanExpr plan targets (not (isAdtShape plan.shape))
  rwReturnExpr = rwPlanExpr plan targets true

  emitOne acc s = acc { stmts = Array.snoc acc.stmts s }
  rwSub acc b wrap =
    let
      rb = rewriteLoopStmts plan acc.nextTmp b
    in
      { nextTmp: rb.nextTmp, stmts: Array.snoc acc.stmts (wrap rb.stmts) }

  step acc stmt = case stmt of
    JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) rhs) | id == plan.accId ->
      let
        emitted = emitPlanAssignRhs plan targets acc.nextTmp rhs
      in
        { nextTmp: emitted.nextTmp, stmts: acc.stmts <> emitted.stmts }
    JsConst bs -> emitOne acc (JsConst (map (\(Tuple id e) -> Tuple id (rwExpr e)) bs))
    JsLet bs -> emitOne acc (JsLet (map (\(Tuple id mb) -> Tuple id (map rwExpr mb)) bs))
    JsExprStmt e -> emitOne acc (JsExprStmt (rwExpr e))
    JsReturn mb -> emitOne acc (JsReturn (map rwReturnExpr mb))
    JsIf c t f ->
      let
        rt = rewriteLoopStmts plan acc.nextTmp t
        rf = rewriteLoopStmts plan rt.nextTmp f
      in
        { nextTmp: rf.nextTmp, stmts: Array.snoc acc.stmts (JsIf (rwExpr c) rt.stmts rf.stmts) }
    JsWhile c b -> rwSub acc b (JsWhile (rwExpr c))
    JsFor r -> rwSub acc r.body \b -> JsFor r
      { initExpr = rwExpr r.initExpr
      , endIdent = map (\(Tuple id e) -> Tuple id (rwExpr e)) r.endIdent
      , cond = rwExpr r.cond
      , step = rwExpr r.step
      , body = b
      }
    JsForIn r -> rwSub acc r.body (\b -> JsForIn r { objExpr = rwExpr r.objExpr, body = b })
    JsLabeled l b -> rwSub acc b (JsLabeled l)
    other -> emitOne acc other

mapArrElem :: (JsExpr -> JsExpr) -> JsArrayElem -> JsArrayElem
mapArrElem f = case _ of
  JsArrayVal e -> JsArrayVal (f e)
  JsArraySpread e -> JsArraySpread (f e)

mapObjElem :: (JsExpr -> JsExpr) -> JsObjElem -> JsObjElem
mapObjElem f = case _ of
  JsObjProp k e -> JsObjProp k (f e)
  JsObjSpread e -> JsObjSpread (f e)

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
