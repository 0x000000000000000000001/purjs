-- | General curried-wrapper unwrapping, pure effect-thunk sinking/inlining,
-- | and local higher-order callback function inlining.
-- | 1. Unwraps saturated curried calls to non-recursive pure/effect forwarding
-- |    wrappers (`(a) => (b) => g(c0, a, b)` and `(a) => () => f$e(a)`).
-- | 2. Sinks pure thunk-returning bindings (`const $1 = f(a); if (c) { $1(); }`)
-- |    directly into their call sites without allocating closures.
-- | 3. Delegates local HOF inlining to `Purjs.JsPass.ThunkSink.HofInline`.
module Purjs.JsPass.ThunkSink
  ( run
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NEA
import Data.Foldable (all, foldl, foldr)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  , identToString
  )
import Purjs.JsPass.AstUtil
  ( countLocalRefsStmts
  , declaredInStmts
  , isImmutablePureExpr
  , isSimpleAtom
  , localRefsInExpr
  , localRefsInStmts
  , mapBlocksBottomUp
  , mutatedVarsInStmts
  )
import Purjs.JsPass.IifeSimplify.BetaReduce (extractPlainArgs)
import Purjs.JsPass.ThunkSink.HofInline
  ( bindArgsSafe
  , inlineLocalHofs
  , matchUnaryStages
  , peelCallStages
  )
import Purjs.JsPass.ThunkSink.NullarySink (sinkPureThunks)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

data WrapperKind
  = PureForward (Array JsIdent) JsExpr (Array JsExpr) (Set JsIdent)
  | PureThunk (Array JsIdent) (Array JsStmt) (Set JsIdent)

run :: Array JsStmt -> Array JsStmt
run stmts =
  let
    topWrappers = collectWrappers Map.empty stmts
  in
    map (runTop topWrappers) stmts

runTop :: Map JsIdent WrapperKind -> JsStmt -> JsStmt
runTop topWrappers stmt =
  let
    mutated = mutatedVarsInStmts [ stmt ]
    stmt1 = rewriteStmtWrappers topWrappers mutated stmt
  in
    case mapBlocksBottomUp false (\b -> inlineLocalHofs mutated (sinkPureThunks b)) [ stmt1 ] of
      [ s ] -> s
      _ -> stmt1

collectWrappers :: Map JsIdent WrapperKind -> Array JsStmt -> Map JsIdent WrapperKind
collectWrappers base = foldl step base
  where
  step acc = case _ of
    JsConst bs ->
      foldl
        ( \m (Tuple id e) -> case classifyWrapper id e of
            Just w -> Map.insert id w m
            Nothing -> Map.delete id m
        )
        acc
        (NEA.toArray bs)
    _ -> acc

classifyWrapper :: JsIdent -> JsExpr -> Maybe WrapperKind
classifyWrapper selfId expr =
  let
    Tuple params inner = peelCurriedParams expr
    pSet = Set.fromFoldable params
  in
    case inner of
      JsArrow [] body
        | countLocalRefsStmts selfId body == 0 ->
            let
              freeVars = Set.difference (localRefsInStmts body) pSet
            in
              Just (PureThunk params body freeVars)
      JsCall target args
        | not (Array.null params)
        , isSimpleTarget target
        , target /= JsVar (Qualified Nothing selfId)
        , Just plainArgs <- extractPlainArgs args
        , Just prefix <- matchForwardSuffix params plainArgs
        , all isSimpleAtom prefix ->
            let
              freeVars = Set.difference
                (foldl (\s e -> Set.union s (localRefsInExpr e)) (localRefsInExpr target) prefix)
                pSet
            in
              if Set.member selfId freeVars then Nothing
              else Just (PureForward params target prefix freeVars)
      _ -> Nothing

wrapperFreeVars :: WrapperKind -> Set JsIdent
wrapperFreeVars = case _ of
  PureForward _ _ _ fv -> fv
  PureThunk _ _ fv -> fv

filterShadowed :: Set JsIdent -> Map JsIdent WrapperKind -> Map JsIdent WrapperKind
filterShadowed shadowed =
  let
    shadowedNames = Set.map identToString shadowed
  in
    Map.filterWithKey
      ( \k w -> not (Set.member (identToString k) shadowedNames)
          && Set.isEmpty
            (Set.intersection shadowedNames (Set.map identToString (wrapperFreeVars w)))
      )

peelCurriedParams :: JsExpr -> Tuple (Array JsIdent) JsExpr
peelCurriedParams = go []
  where
  go acc = case _ of
    JsArrow [ p ] [ JsReturn (Just body) ] -> go (Array.snoc acc p) body
    other -> Tuple acc other

isSimpleTarget :: JsExpr -> Boolean
isSimpleTarget = case _ of
  JsVar _ -> true
  _ -> false

matchForwardSuffix :: Array JsIdent -> Array JsExpr -> Maybe (Array JsExpr)
matchForwardSuffix params args =
  let
    prefixLen = Array.length args - Array.length params
  in
    if prefixLen < 0 then Nothing
    else
      let
        prefix = Array.take prefixLen args
        suffix = Array.drop prefixLen args
      in
        if
          Array.all identity
            (Array.zipWith (\p e -> e == JsVar (Qualified Nothing p)) params suffix) then Just
          prefix
        else Nothing

rewriteBlockWrappers :: Map JsIdent WrapperKind -> Set JsIdent -> Array JsStmt -> Array JsStmt
rewriteBlockWrappers outerWrappers mutated stmts =
  let
    safeOuter = filterShadowed (declaredInStmts stmts) outerWrappers
    localWrappers = collectWrappers safeOuter stmts
  in
    map (rewriteStmtWrappers localWrappers mutated) stmts

rewriteStmtWrappers :: Map JsIdent WrapperKind -> Set JsIdent -> JsStmt -> JsStmt
rewriteStmtWrappers wrappers mutated = goStmt
  where
  goBlock w = rewriteBlockWrappers w mutated

  goStmt = case _ of
    JsConst bs -> JsConst (map (\(Tuple id e) -> Tuple id (goExpr e)) bs)
    JsLet bs -> JsLet (map (\(Tuple id mb) -> Tuple id (map goExpr mb)) bs)
    JsExprStmt e -> JsExprStmt (goExpr e)
    JsReturn mb -> JsReturn (map goExpr mb)
    JsIf c t f -> JsIf (goExpr c) (goBlock wrappers t) (goBlock wrappers f)
    JsWhile c b -> JsWhile (goExpr c) (goBlock wrappers b)
    JsFor r ->
      let
        forShad = Set.insert r.initIdent
          (maybe Set.empty (\(Tuple eid _) -> Set.singleton eid) r.endIdent)
        w' = filterShadowed forShad wrappers
      in
        JsFor r
          { initExpr = goExpr r.initExpr
          , endIdent = map (\(Tuple id e) -> Tuple id (goExpr e)) r.endIdent
          , cond = rewriteExprWrappers w' mutated r.cond
          , step = rewriteExprWrappers w' mutated r.step
          , body = goBlock w' r.body
          }
    JsForIn r ->
      let
        w' = filterShadowed (Set.singleton r.keyIdent) wrappers
      in
        JsForIn r { objExpr = goExpr r.objExpr, body = goBlock w' r.body }
    JsLabeled l b -> JsLabeled l (goBlock wrappers b)
    JsSwitch scrut cases def ->
      let
        switchDecls = Set.union (declaredInStmts def)
          (foldl (\s (Tuple _ b) -> Set.union s (declaredInStmts b)) Set.empty cases)
        ws = filterShadowed switchDecls wrappers
      in
        JsSwitch (goExpr scrut)
          (map (\(Tuple k b) -> Tuple (goExpr k) (goBlock ws b)) cases)
          (goBlock ws def)
    other -> other

  goExpr = rewriteExprWrappers wrappers mutated

rewriteExprWrappers :: Map JsIdent WrapperKind -> Set JsIdent -> JsExpr -> JsExpr
rewriteExprWrappers wrappers mutated = goExpr
  where
  goExpr expr = case expr of
    JsCall _ _ -> case tryUnwrapCall wrappers mutated expr of
      Just (Tuple unwrappedId rewritten) ->
        rewriteExprWrappers (Map.delete unwrappedId wrappers) mutated rewritten
      Nothing -> descend expr
    _ -> descend expr

  descend = case _ of
    JsRuntimeCall h args -> JsRuntimeCall h (map goExpr args)
    JsIntrinsic op args -> JsIntrinsic op (map goExpr args)
    JsArray es -> JsArray (map mapArr es)
    JsObject es -> JsObject (map mapObj es)
    JsProp e p -> JsProp (goExpr e) p
    JsIndex a b -> JsIndex (goExpr a) (goExpr b)
    JsCall fn args -> JsCall (goExpr fn) (map mapArr args)
    JsNew fn args -> JsNew (goExpr fn) (map mapArr args)
    JsArrow ps b ->
      JsArrow ps (rewriteBlockWrappers (filterShadowed (Set.fromFoldable ps) wrappers) mutated b)
    JsUnary op e -> JsUnary op (goExpr e)
    JsBinary op a b -> JsBinary op (goExpr a) (goExpr b)
    JsTernary c t f -> JsTernary (goExpr c) (goExpr t) (goExpr f)
    JsAssign a b -> JsAssign (goExpr a) (goExpr b)
    JsSeq es -> JsSeq (map goExpr es)
    JsPure e -> JsPure (goExpr e)
    JsComment l e -> JsComment l (goExpr e)
    other -> other

  mapArr = case _ of
    JsArrayVal e -> JsArrayVal (goExpr e)
    JsArraySpread e -> JsArraySpread (goExpr e)

  mapObj = case _ of
    JsObjProp k e -> JsObjProp k (goExpr e)
    JsObjSpread e -> JsObjSpread (goExpr e)

tryUnwrapCall :: Map JsIdent WrapperKind -> Set JsIdent -> JsExpr -> Maybe (Tuple JsIdent JsExpr)
tryUnwrapCall wrappers mutated expr =
  let
    Tuple head stages = peelCallStages expr
  in
    case head of
      JsVar (Qualified Nothing fnId) -> case Map.lookup fnId wrappers of
        Just (PureForward params target prefix _)
          | Just argVals <- matchUnaryStages (Array.length params) stages ->
              Just (Tuple fnId (JsCall target (map JsArrayVal (prefix <> argVals))))
          | k <- Array.length stages
          , k > 0 && k < Array.length params
          , Just argVals <- matchUnaryStages k stages
          , all (isImmutablePureExpr mutated) argVals
          , remParams <- Array.drop k params
          , usedNames <-
              Set.map identToString $
                foldl (\s e -> Set.union s (localRefsInExpr e)) (localRefsInExpr target)
                  (prefix <> argVals)
          , all (\p -> not (Set.member (identToString p) usedNames)) remParams ->
              let
                call = JsCall target
                  ( map JsArrayVal
                      (prefix <> argVals <> map (JsVar <<< Qualified Nothing) remParams)
                  )
              in
                Just
                  (Tuple fnId (foldr (\p b -> JsArrow [ p ] [ JsReturn (Just b) ]) call remParams))
        Just (PureThunk params body _)
          | Array.length stages == Array.length params + 1
          , Just { init: argStages, last: [] } <- Array.unsnoc stages
          , Just argVals <- matchUnaryStages (Array.length params) argStages ->
              Just (Tuple fnId (JsCall (JsArrow [] (bindArgsSafe mutated params argVals body)) []))
          | Array.length stages == Array.length params
          , not (Array.null params)
          , Just argVals <- matchUnaryStages (Array.length params) stages
          , all (isImmutablePureExpr mutated) argVals ->
              Just (Tuple fnId (JsArrow [] (bindArgsSafe mutated params argVals body)))
        _ -> Nothing
      _ -> Nothing
