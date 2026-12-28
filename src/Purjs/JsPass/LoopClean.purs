-- | Loop and control-flow cleanup:
-- | 1. Propagates constant local integer tag bindings and proven equality /
-- |    inequality guards (`if (a === b) { return ...; } if (a !== b) { ... }`)
-- |    on pure immutable expressions, eliminating statically dead branches and
-- |    splicing statically taken ones (sound for all JS values including NaN).
-- | 2. Strips unreachable statements following an unconditional return, continue,
-- |    break, or exhaustive if/else return (e.g. dead trailing `$runtime.fail()`).
-- | 3. Strips redundant trailing `continue;` at the end of `while` / `for` bodies.
module Purjs.JsPass.LoopClean
  ( run
  , runOpt
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  )
import Purjs.JsPass.AstUtil
  ( endsWithControlTransfer
  , isImmutablePureExpr
  , isPureExpr
  , localRefsInExpr
  , mapArrayOpt
  , mapBlocksBottomUpOpt
  , mutatedVarsInStmts
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

run :: Array JsStmt -> Array JsStmt
run stmts = fromMaybe stmts (runOpt stmts)

runOpt :: Array JsStmt -> Maybe (Array JsStmt)
runOpt stmts = mapArrayOpt cleanTopStmtOpt stmts
  where
  cleanTopStmtOpt stmt
    | not (stmtNeedsClean stmt) = Nothing
    | otherwise =
        let
          mutated = mutatedVarsInStmts [ stmt ]
        in
          case mapBlocksBottomUpOpt false (cleanBlockOpt mutated) [ stmt ] of
            Just [ s' ] -> Just s'
            _ -> Nothing

stmtNeedsClean :: JsStmt -> Boolean
stmtNeedsClean = case _ of
  JsIf _ _ _ -> true
  JsWhile _ _ -> true
  JsFor _ -> true
  JsForIn _ -> true
  JsSwitch _ _ _ -> true
  JsConst bs -> Array.any (\(Tuple _ e) -> exprHasControlOrFail e) (NonEmptyArray.toArray bs)
  JsLet bs -> Array.any (\(Tuple _ mb) -> maybe false exprHasControlOrFail mb)
    (NonEmptyArray.toArray bs)
  JsExprStmt e -> exprHasControlOrFail e
  JsReturn (Just e) -> exprHasControlOrFail e
  _ -> false
  where
  exprHasControlOrFail = case _ of
    JsRuntimeCall "fail" [] -> true
    JsArrow _ b -> Array.any stmtNeedsClean b || Array.length b > 1
    JsArray es -> Array.any (exprHasControlOrFail <<< arrE) es
    JsObject es -> Array.any (exprHasControlOrFail <<< objE) es
    JsProp e _ -> exprHasControlOrFail e
    JsIndex a b -> exprHasControlOrFail a || exprHasControlOrFail b
    JsCall fn args -> exprHasControlOrFail fn || Array.any (exprHasControlOrFail <<< arrE) args
    JsNew fn args -> exprHasControlOrFail fn || Array.any (exprHasControlOrFail <<< arrE) args
    JsUnary _ e -> exprHasControlOrFail e
    JsBinary _ a b -> exprHasControlOrFail a || exprHasControlOrFail b
    JsTernary c t f -> exprHasControlOrFail c || exprHasControlOrFail t || exprHasControlOrFail f
    JsAssign a b -> exprHasControlOrFail a || exprHasControlOrFail b
    JsSeq es -> Array.any exprHasControlOrFail es
    JsPure e -> exprHasControlOrFail e
    JsComment _ e -> exprHasControlOrFail e
    JsRuntimeCall _ args -> Array.any exprHasControlOrFail args
    JsIntrinsic _ args -> Array.any exprHasControlOrFail args
    _ -> false

  arrE = case _ of
    JsArrayVal e -> e
    JsArraySpread e -> e

  objE = case _ of
    JsObjProp _ e -> e
    JsObjSpread e -> e

cleanBlockOpt :: Set JsIdent -> Array JsStmt -> Maybe (Array JsStmt)
cleanBlockOpt mutated stmts =
  let
    mFolded =
      if Array.any needsGuardFold stmts then foldKnownGuardsOpt mutated emptyGuardState stmts
      else Nothing
    s1 = fromMaybe stmts mFolded
    mPruned =
      if Array.length s1 <= 1 then Nothing
      else trimDeadAfterTransferOpt s1
    s2 = fromMaybe s1 mPruned
    mLooped =
      if Array.any isLoopStmt s2 then mapArrayOpt cleanLoopStmtOpt s2
      else Nothing
  in
    case mFolded, mPruned, mLooped of
      Nothing, Nothing, Nothing -> Nothing
      _, _, Just s3 -> Just s3
      _, Just s2', Nothing -> Just s2'
      Just s1', Nothing, Nothing -> Just s1'
  where
  needsGuardFold = case _ of
    JsIf _ _ _ -> true
    JsConst bs -> case NonEmptyArray.toArray bs of
      [ Tuple _ (JsRuntimeCall "fail" []) ] -> true
      _ -> false
    _ -> false

  isLoopStmt = case _ of
    JsWhile _ _ -> true
    JsFor _ -> true
    JsForIn _ -> true
    _ -> false

type GuardState =
  { constInts :: Map.Map JsIdent Int
  , knownTags :: Map.Map JsIdent Int
  , knownEq :: Array (Tuple JsExpr JsExpr)
  , knownNotEq :: Array (Tuple JsExpr JsExpr)
  , knownTruthy :: Array JsExpr
  , knownFalsy :: Array JsExpr
  , out :: Array JsStmt
  }

emptyGuardState :: GuardState
emptyGuardState =
  { constInts: Map.empty
  , knownTags: Map.empty
  , knownEq: []
  , knownNotEq: []
  , knownTruthy: []
  , knownFalsy: []
  , out: []
  }

dropBoundFacts :: Set JsIdent -> GuardState -> GuardState
dropBoundFacts ids st
  | Set.isEmpty ids = st
  | otherwise =
      let
        keepExpr e = Set.isEmpty (Set.intersection ids (localRefsInExpr e))
        keepPair (Tuple a b) = keepExpr a && keepExpr b
      in
        st
          { constInts = foldl (flip Map.delete) st.constInts ids
          , knownTags = foldl (flip Map.delete) st.knownTags ids
          , knownEq = Array.filter keepPair st.knownEq
          , knownNotEq = Array.filter keepPair st.knownNotEq
          , knownTruthy = Array.filter keepExpr st.knownTruthy
          , knownFalsy = Array.filter keepExpr st.knownFalsy
          }

dropPropFacts :: GuardState -> GuardState
dropPropFacts st =
  let
    noProp = not <<< hasPropExpr
    keepPair (Tuple a b) = noProp a && noProp b
  in
    st
      { knownEq = Array.filter keepPair st.knownEq
      , knownNotEq = Array.filter keepPair st.knownNotEq
      , knownTruthy = Array.filter noProp st.knownTruthy
      , knownFalsy = Array.filter noProp st.knownFalsy
      }

hasPropExpr :: JsExpr -> Boolean
hasPropExpr = case _ of
  JsProp _ _ -> true
  JsUnary _ e -> hasPropExpr e
  JsBinary _ a b -> hasPropExpr a || hasPropExpr b
  JsTernary c t f -> hasPropExpr c || hasPropExpr t || hasPropExpr f
  JsComment _ e -> hasPropExpr e
  _ -> false

isGuardExpr :: Set JsIdent -> JsExpr -> Boolean
isGuardExpr mutated = go
  where
  go = case _ of
    JsProp base prop | prop /= "value" && prop /= "length" -> go base
    JsComment _ e -> go e
    e -> isImmutablePureExpr mutated e

assumeCond :: Set JsIdent -> Boolean -> JsExpr -> GuardState -> GuardState
assumeCond mutated truthy cond st = case cond of
  JsBinary JsEq a b | isGuardExpr mutated a && isGuardExpr mutated b ->
    if truthy then st { knownEq = Array.snoc st.knownEq (Tuple a b) }
    else st { knownNotEq = Array.snoc st.knownNotEq (Tuple a b) }
  JsBinary JsNotEq a b | isGuardExpr mutated a && isGuardExpr mutated b ->
    if truthy then st { knownNotEq = Array.snoc st.knownNotEq (Tuple a b) }
    else st { knownEq = Array.snoc st.knownEq (Tuple a b) }
  JsUnary JsNot inner | isGuardExpr mutated inner ->
    if truthy then st { knownFalsy = Array.snoc st.knownFalsy inner }
    else st { knownTruthy = Array.snoc st.knownTruthy inner }
  e | isGuardExpr mutated e ->
    if truthy then st { knownTruthy = Array.snoc st.knownTruthy e }
    else st { knownFalsy = Array.snoc st.knownFalsy e }
  _ -> st

foldKnownGuardsOpt :: Set JsIdent -> GuardState -> Array JsStmt -> Maybe (Array JsStmt)
foldKnownGuardsOpt mutated initState stmts =
  let
    Tuple changed finalSt = foldl (stepGuard mutated) (Tuple false (initState { out = [] })) stmts
  in
    if changed then Just finalSt.out else Nothing

stepGuard :: Set JsIdent -> Tuple Boolean GuardState -> JsStmt -> Tuple Boolean GuardState
stepGuard mutated (Tuple ch acc) stmt = case stmt of
  JsConst bs
    | [ Tuple _ (JsRuntimeCall "fail" []) ] <- NonEmptyArray.toArray bs ->
        Tuple true (acc { out = Array.snoc acc.out (JsExprStmt (JsRuntimeCall "fail" [])) })
    | otherwise ->
        let
          arr = NonEmptyArray.toArray bs
          ids = foldl (\s (Tuple id _) -> Set.insert id s) Set.empty arr
          acc0 = dropBoundFacts ids acc
          acc1 =
            if Array.any (\(Tuple _ e) -> not (isPureExpr e)) arr then dropPropFacts acc0
            else acc0
          nextInts = foldl
            ( \m (Tuple id e) -> case extractInt e of
                Just n -> Map.insert id n m
                Nothing -> m
            )
            acc1.constInts
            arr
        in
          Tuple ch (acc1 { constInts = nextInts, out = Array.snoc acc1.out stmt })
  JsLet bs ->
    let
      arr = NonEmptyArray.toArray bs
      ids = foldl (\s (Tuple id _) -> Set.insert id s) Set.empty arr
      acc0 = dropBoundFacts ids acc
      acc1 =
        if Array.any (\(Tuple _ mb) -> maybe false (not <<< isPureExpr) mb) arr then
          dropPropFacts acc0
        else acc0
    in
      Tuple ch (acc1 { out = Array.snoc acc1.out stmt })
  JsIf cond thenBody elseBody -> stepGuardIf mutated ch acc cond thenBody elseBody
  _ -> Tuple ch ((dropPropFacts acc) { out = Array.snoc acc.out stmt })

stepGuardIf
  :: Set JsIdent
  -> Boolean
  -> GuardState
  -> JsExpr
  -> Array JsStmt
  -> Array JsStmt
  -> Tuple Boolean GuardState
stepGuardIf mutated ch acc cond thenBody elseBody = case evalKnownCond acc cond of
  Just true ->
    let
      folded = fromMaybe thenBody (foldKnownGuardsOpt mutated acc thenBody)
    in
      Tuple true ((dropPropFacts acc) { out = acc.out <> folded })
  Just false ->
    let
      folded = fromMaybe elseBody (foldKnownGuardsOpt mutated acc elseBody)
    in
      Tuple true ((dropPropFacts acc) { out = acc.out <> folded })
  Nothing ->
    let
      baseSt = if isPureExpr cond then acc else dropPropFacts acc
      thenState = assumeCond mutated true cond
        (baseSt { knownTags = refineTagsFromCond mutated baseSt.knownTags cond })
      elseState = assumeCond mutated false cond baseSt
      mThen = foldKnownGuardsOpt mutated thenState thenBody
      mElse =
        if Array.null elseBody then Nothing
        else foldKnownGuardsOpt mutated elseState elseBody
      ch' = ch || maybe false (const true) mThen || maybe false (const true) mElse
      thenBody' = fromMaybe thenBody mThen
      elseBody' = fromMaybe elseBody mElse
      acc' = baseSt { out = Array.snoc acc.out (JsIf cond thenBody' elseBody') }
    in
      if Array.null elseBody' && endsWithControlTransfer thenBody' then
        Tuple ch' (assumeCond mutated false cond acc')
      else Tuple ch' (dropPropFacts acc')

evalKnownCond :: GuardState -> JsExpr -> Maybe Boolean
evalKnownCond acc expr = case expr of
  JsBinary JsEq (JsProp (JsVar (Qualified Nothing id)) "tag") rhs
    | Just known <- Map.lookup id acc.knownTags, Just k <- extractInt rhs -> Just (known == k)
  JsBinary JsEq (JsVar (Qualified Nothing id)) rhs
    | Just known <- Map.lookup id acc.constInts, Just k <- extractInt rhs -> Just (known == k)
  JsBinary JsNotEq (JsVar (Qualified Nothing id)) rhs
    | Just known <- Map.lookup id acc.constInts, Just k <- extractInt rhs -> Just (known /= k)
  JsBinary JsEq a b
    | hasPair a b acc.knownEq -> Just true
    | hasPair a b acc.knownNotEq -> Just false
  JsBinary JsNotEq a b
    | hasPair a b acc.knownNotEq -> Just true
    | hasPair a b acc.knownEq -> Just false
  JsUnary JsNot inner
    | Array.elem inner acc.knownFalsy -> Just true
    | Array.elem inner acc.knownTruthy -> Just false
  _
    | Array.elem expr acc.knownTruthy -> Just true
    | Array.elem expr acc.knownFalsy -> Just false
    | otherwise -> Nothing
  where
  hasPair a b pairs =
    Array.any (\(Tuple x y) -> (x == a && y == b) || (x == b && y == a)) pairs

refineTagsFromCond :: Set JsIdent -> Map.Map JsIdent Int -> JsExpr -> Map.Map JsIdent Int
refineTagsFromCond mutated cur = case _ of
  JsBinary JsEq (JsProp (JsVar (Qualified Nothing id)) "tag") rhs
    | not (Set.member id mutated)
    , Just k <- extractInt rhs ->
        Map.insert id k cur
  _ -> cur

extractInt :: JsExpr -> Maybe Int
extractInt = case _ of
  JsInt n -> Just n
  JsComment _ (JsInt n) -> Just n
  _ -> Nothing

trimDeadAfterTransferOpt :: Array JsStmt -> Maybe (Array JsStmt)
trimDeadAfterTransferOpt stmts =
  let
    n = Array.length stmts
    scan i
      | i + 1 >= n = Nothing
      | otherwise = case Array.index stmts i of
          Just s | endsWithControlTransfer [ s ] -> Just (Array.take (i + 1) stmts)
          _ -> scan (i + 1)
  in
    scan 0

cleanLoopStmtOpt :: JsStmt -> Maybe JsStmt
cleanLoopStmtOpt = case _ of
  JsWhile c b ->
    let
      mFold = foldWhileEntryGuardOpt c b
      b1 = fromMaybe b mFold
      mStrip = stripTrailingContinueOpt b1
    in
      case mFold, mStrip of
        Nothing, Nothing -> Nothing
        _, Just b2 -> Just (JsWhile c b2)
        Just b1', Nothing -> Just (JsWhile c b1')
  JsFor r -> map (\b' -> JsFor r { body = b' }) (stripTrailingContinueOpt r.body)
  JsForIn r -> map (\b' -> JsForIn r { body = b' }) (stripTrailingContinueOpt r.body)
  _ -> Nothing

-- | At entry to `while (cond) { body }`, fold leading `if (cond)` / `if (!cond)`.
foldWhileEntryGuardOpt :: JsExpr -> Array JsStmt -> Maybe (Array JsStmt)
foldWhileEntryGuardOpt cond body
  | not (isPureWhileEntryCond cond) = Nothing
  | otherwise = go 0 []
      where
      condRefs = localRefsInExpr cond
      len = Array.length body
      go i acc
        | i >= len = Nothing
        | otherwise = case Array.index body i of
            Just (JsIf c2 t2 f2)
              | c2 == cond -> Just (acc <> t2 <> Array.drop (i + 1) body)
              | c2 == JsUnary JsNot cond -> Just (acc <> f2 <> Array.drop (i + 1) body)
            Just stmt@(JsConst bs)
              | Array.all (\(Tuple id e) -> not (Set.member id condRefs) && isPureExpr e)
                  (NonEmptyArray.toArray bs) ->
                  go (i + 1) (Array.snoc acc stmt)
            _ -> Nothing

isPureWhileEntryCond :: JsExpr -> Boolean
isPureWhileEntryCond = case _ of
  JsVar _ -> true
  JsInt _ -> true
  JsBool _ -> true
  JsProp (JsVar _) _ -> true
  JsUnary JsNot e -> isPureWhileEntryCond e
  JsBinary op a b | op /= JsInstanceOf -> isPureWhileEntryCond a && isPureWhileEntryCond b
  JsComment _ e -> isPureWhileEntryCond e
  _ -> false

stripTrailingContinueOpt :: Array JsStmt -> Maybe (Array JsStmt)
stripTrailingContinueOpt stmts = case Array.unsnoc stmts of
  Just { init, last: JsContinue } -> Just init
  Just { init, last: JsIf c t f } ->
    let
      mt = stripTrailingContinueOpt t
      mf = if Array.null f then Nothing else stripTrailingContinueOpt f
    in
      case mt, mf of
        Nothing, Nothing -> Nothing
        _, _ -> Just (Array.snoc init (JsIf c (fromMaybe t mt) (fromMaybe f mf)))
  _ -> Nothing
