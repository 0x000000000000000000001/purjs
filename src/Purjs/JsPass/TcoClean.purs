-- | Self-TCO invariant parameter elimination.
-- | In any TCO loop `(a0$copy, a1$copy, ...) => { let a0 = a0$copy, ...; while (...) { const p0 = a0, ...; ... } }`,
-- | parameters that are only ever assigned back to themselves (`a_i = p_i` or
-- | `a_i = a_i`) across all tail-call sites are promoted directly to arrow
-- | parameters, dropping their `let` copies, per-iteration `const` aliases, and
-- | redundant tail-jump self-assignments.
module Purjs.JsPass.TcoClean
  ( run
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all, foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..), fst, snd)
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  , identToString
  )
import Purjs.JsPass.AstUtil
  ( countLocalRefsExpr
  , countLocalRefsStmts
  , localRefsInStmts
  , mapExprsBottomUp
  , mutatedVarsInStmts
  , substStmts
  )
import Purjs.JsPass.Scope (allDeclaredInStmts)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type InvariantSlot =
  { copyId :: JsIdent
  , letId :: JsIdent
  , aliasId :: JsIdent
  }

run :: Array JsStmt -> Array JsStmt
run = mapExprsBottomUp cleanTcoArrow

cleanTcoArrow :: JsExpr -> JsExpr
cleanTcoArrow expr = case expr of
  JsArrow params body
    | Array.length params >= 2
    , Just rewritten <- tryCleanTco params body ->
        rewritten
  other -> other

tryCleanTco :: Array JsIdent -> Array JsStmt -> Maybe JsExpr
tryCleanTco params body = do
  s0 <- Array.index body 0
  s1 <- Array.index body 1
  let tailAfterLoop = Array.drop 2 body
  letBinds <- case s0 of
    JsLet bs -> Just (NonEmptyArray.toArray bs)
    _ -> Nothing
  Tuple loopCond loopBody <- case s1 of
    JsWhile c b -> Just (Tuple c b)
    _ -> Nothing
  headStmt <- Array.index loopBody 0
  constBinds <- case headStmt of
    JsConst bs -> Just (NonEmptyArray.toArray bs)
    _ -> Nothing
  let
    loopRest = Array.drop 1 loopBody
    copySet = Set.fromFoldable params
    -- Map copyId -> letId for direct `let a_i = a_i$copy` bindings.
    letByCopy = foldl
      ( \m (Tuple letId mbInit) -> case mbInit of
          Just (JsVar (Qualified Nothing cid)) | Set.member cid copySet ->
            Map.insert cid letId m
          _ -> m
      )
      Map.empty
      letBinds
    -- Map letId -> aliasId for header `const p_i = a_i` bindings.
    aliasByLet = foldl
      ( \m (Tuple aliasId rhs) -> case rhs of
          JsVar (Qualified Nothing lid) -> Map.insert lid aliasId m
          _ -> m
      )
      Map.empty
      constBinds
    mutatedInRest = mutatedVarsInStmts loopRest
    innerDeclNames = Set.map identToString (allDeclaredInStmts loopRest)
    postLoopRefs = localRefsInStmts tailAfterLoop
    otherParamAndLetNames = Set.fromFoldable
      (map identToString params <> map (identToString <<< fst) letBinds)
    ctx =
      { s0
      , letByCopy
      , aliasByLet
      , mutatedInRest
      , innerDeclNames
      , postLoopRefs
      , otherNames: otherParamAndLetNames
      , loopCond
      , loopBody
      , tailAfterLoop
      }
    candidates = Array.mapMaybe (checkInvariantSlot ctx) params
    -- Ensure chosen alias names are pairwise distinct.
    uniqueSlots = dedupAliases candidates
  if Array.null uniqueSlots then Nothing
  else Just (applySlots uniqueSlots params letBinds loopCond constBinds loopRest tailAfterLoop)

type SlotCheckCtx =
  { s0 :: JsStmt
  , letByCopy :: Map JsIdent JsIdent
  , aliasByLet :: Map JsIdent JsIdent
  , mutatedInRest :: Set JsIdent
  , innerDeclNames :: Set String
  , postLoopRefs :: Set JsIdent
  , otherNames :: Set String
  , loopCond :: JsExpr
  , loopBody :: Array JsStmt
  , tailAfterLoop :: Array JsStmt
  }

checkInvariantSlot :: SlotCheckCtx -> JsIdent -> Maybe InvariantSlot
checkInvariantSlot ctx copyId = do
  letId <- Map.lookup copyId ctx.letByCopy
  aliasId <- Map.lookup letId ctx.aliasByLet
  let aliasStr = identToString aliasId
  if Set.member aliasId ctx.mutatedInRest then Nothing
  else if Set.member aliasStr ctx.innerDeclNames then Nothing
  else if Set.member aliasStr ctx.otherNames then Nothing
  else if Set.member letId ctx.postLoopRefs then Nothing
  else if countLocalRefsExpr letId ctx.loopCond > 0 then Nothing
  else if countLocalRefsStmts copyId [ ctx.s0 ] /= 1 then Nothing
  else if countLocalRefsStmts copyId (ctx.loopBody <> ctx.tailAfterLoop) > 0 then Nothing
  else if not (onlySelfAssignedInStmts letId aliasId (Array.drop 1 ctx.loopBody)) then Nothing
  else Just { copyId, letId, aliasId }

dedupAliases :: Array InvariantSlot -> Array InvariantSlot
dedupAliases = _.out <<< foldl step { seen: Set.empty, out: [] }
  where
  step acc slot =
    let
      nm = identToString slot.aliasId
    in
      if Set.member nm acc.seen then acc
      else { seen: Set.insert nm acc.seen, out: Array.snoc acc.out slot }

applySlots
  :: Array InvariantSlot
  -> Array JsIdent
  -> Array (Tuple JsIdent (Maybe JsExpr))
  -> JsExpr
  -> Array (Tuple JsIdent JsExpr)
  -> Array JsStmt
  -> Array JsStmt
  -> JsExpr
applySlots slots params letBinds loopCond constBinds loopRest tailAfterLoop =
  let
    copyToAlias = Map.fromFoldable (map (\s -> Tuple s.copyId s.aliasId) slots)
    invLets = Set.fromFoldable (map _.letId slots)
    invAliases = Set.fromFoldable (map _.aliasId slots)
    params' = map
      ( \p -> case Map.lookup p copyToAlias of
          Just a -> a
          Nothing -> p
      )
      params
    letBinds' = Array.filter (\(Tuple lid _) -> not (Set.member lid invLets)) letBinds
    constBinds' = Array.filter (\(Tuple aid _) -> not (Set.member aid invAliases)) constBinds
    strippedRest = stripSelfAssigns invLets loopRest
    substRest = foldl
      (\stmts s -> substStmts s.letId (JsVar (Qualified Nothing s.aliasId)) stmts)
      strippedRest
      slots
    newLoopBody = case NonEmptyArray.fromArray constBinds' of
      Just ne -> Array.cons (JsConst ne) substRest
      Nothing -> substRest
    loopStmt = JsWhile loopCond newLoopBody
    newBody = case NonEmptyArray.fromArray letBinds' of
      Just ne -> [ JsLet ne, loopStmt ] <> tailAfterLoop
      Nothing -> [ loopStmt ] <> tailAfterLoop
  in
    JsArrow params' newBody

-- | True when every assignment to `letId` inside `stmts` is a statement-level
-- | self-reassignment `letId = aliasId;` or `letId = letId;`, with no expression-
-- | level assignment to `letId` anywhere.
onlySelfAssignedInStmts :: JsIdent -> JsIdent -> Array JsStmt -> Boolean
onlySelfAssignedInStmts letId aliasId = all checkStmt
  where
  checkStmt = case _ of
    JsExprStmt (JsAssign (JsVar (Qualified Nothing lhs)) (JsVar (Qualified Nothing rhs)))
      | lhs == letId -> rhs == aliasId || rhs == letId
    JsExprStmt e -> noAssignExpr e
    JsConst bs -> all (noAssignExpr <<< snd) (NonEmptyArray.toArray bs)
    JsLet bs -> all (maybe true noAssignExpr <<< snd) (NonEmptyArray.toArray bs)
    JsReturn mb -> maybe true noAssignExpr mb
    JsIf c t f -> noAssignExpr c && onlySelfAssignedInStmts letId aliasId t
      && onlySelfAssignedInStmts letId aliasId f
    JsWhile c b -> noAssignExpr c && onlySelfAssignedInStmts letId aliasId b
    JsFor r ->
      noAssignExpr r.initExpr
        && maybe true (noAssignExpr <<< snd) r.endIdent
        && noAssignExpr r.cond
        && noAssignExpr r.step
        && onlySelfAssignedInStmts letId aliasId r.body
    JsForIn r -> noAssignExpr r.objExpr && onlySelfAssignedInStmts letId aliasId r.body
    JsLabeled _ b -> onlySelfAssignedInStmts letId aliasId b
    _ -> true

  noAssignExpr = case _ of
    JsAssign (JsVar (Qualified Nothing lhs)) rhs -> lhs /= letId && noAssignExpr rhs
    JsAssign lhs rhs -> noAssignExpr lhs && noAssignExpr rhs
    JsUnary _ e -> noAssignExpr e
    JsBinary _ a b -> noAssignExpr a && noAssignExpr b
    JsTernary c t f -> noAssignExpr c && noAssignExpr t && noAssignExpr f
    JsProp e _ -> noAssignExpr e
    JsIndex a b -> noAssignExpr a && noAssignExpr b
    JsCall fn args -> noAssignExpr fn && all (noAssignExpr <<< arrE) args
    JsNew fn args -> noAssignExpr fn && all (noAssignExpr <<< arrE) args
    JsRuntimeCall _ args -> all noAssignExpr args
    JsIntrinsic _ args -> all noAssignExpr args
    JsArray es -> all (noAssignExpr <<< arrE) es
    JsObject es -> all (noAssignExpr <<< objE) es
    JsArrow params b ->
      if Array.elem letId params then true
      else not (Array.elem aliasId params) && onlySelfAssignedInStmts letId aliasId b
    JsSeq es -> all noAssignExpr es
    JsPure e -> noAssignExpr e
    JsComment _ e -> noAssignExpr e
    _ -> true

  arrE = case _ of
    JsArrayVal e -> e
    JsArraySpread e -> e

  objE = case _ of
    JsObjProp _ e -> e
    JsObjSpread e -> e

stripSelfAssigns :: Set JsIdent -> Array JsStmt -> Array JsStmt
stripSelfAssigns invLets = Array.mapMaybe go
  where
  go = case _ of
    JsExprStmt (JsAssign (JsVar (Qualified Nothing lhs)) _)
      | Set.member lhs invLets -> Nothing
    JsConst bs -> Just (JsConst (map (\(Tuple id e) -> Tuple id (stripExpr e)) bs))
    JsLet bs -> Just (JsLet (map (\(Tuple id mb) -> Tuple id (map stripExpr mb)) bs))
    JsExprStmt e -> Just (JsExprStmt (stripExpr e))
    JsReturn mb -> Just (JsReturn (map stripExpr mb))
    JsIf c t f -> Just
      (JsIf (stripExpr c) (stripSelfAssigns invLets t) (stripSelfAssigns invLets f))
    JsWhile c b -> Just (JsWhile (stripExpr c) (stripSelfAssigns invLets b))
    JsFor r -> Just (JsFor r { body = stripSelfAssigns invLets r.body })
    JsForIn r -> Just (JsForIn r { body = stripSelfAssigns invLets r.body })
    JsLabeled l b -> Just (JsLabeled l (stripSelfAssigns invLets b))
    other -> Just other

  stripExpr = case _ of
    JsArrow params b ->
      let
        rem = foldl (flip Set.delete) invLets params
      in
        if Set.isEmpty rem then JsArrow params b
        else JsArrow params (stripSelfAssigns rem b)
    JsCall fn args -> JsCall (stripExpr fn) (map stripArr args)
    JsUnary op e -> JsUnary op (stripExpr e)
    JsBinary op a b -> JsBinary op (stripExpr a) (stripExpr b)
    JsTernary c t f -> JsTernary (stripExpr c) (stripExpr t) (stripExpr f)
    JsAssign a b -> JsAssign (stripExpr a) (stripExpr b)
    JsSeq es -> JsSeq (map stripExpr es)
    JsComment l e -> JsComment l (stripExpr e)
    other -> other

  stripArr = case _ of
    JsArrayVal e -> JsArrayVal (stripExpr e)
    JsArraySpread e -> JsArraySpread (stripExpr e)
