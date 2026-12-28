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
import Purjs.JsPass.Scope (allBoundInStmts)
import Purjs.JsPass.ThunkSink.HofInline
  ( bindArgsSafe
  , inlineLocalHofs
  , matchUnaryStages
  , peelCallStages
  )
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
  in
    case mapBlocksBottomUp false (rewriteBlock topWrappers mutated) [ stmt ] of
      [ s ] -> s
      _ -> stmt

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
  Map.filterWithKey
    ( \k w -> not (Set.member k shadowed) && Set.isEmpty
        (Set.intersection shadowed (wrapperFreeVars w))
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

rewriteBlock :: Map JsIdent WrapperKind -> Set JsIdent -> Array JsStmt -> Array JsStmt
rewriteBlock topWrappers mutated stmts =
  let
    blockDecls = declaredInStmts stmts
    safeOuter = filterShadowed blockDecls topWrappers
    localWrappers = collectWrappers safeOuter stmts
    s1 = map (rewriteStmtWrappers localWrappers mutated) stmts
    s2 = sinkPureThunks s1
  in
    inlineLocalHofs mutated s2

rewriteStmtWrappers :: Map JsIdent WrapperKind -> Set JsIdent -> JsStmt -> JsStmt
rewriteStmtWrappers wrappers mutated = goStmt
  where
  goStmt = case _ of
    JsConst bs -> JsConst (map (\(Tuple id e) -> Tuple id (goExpr e)) bs)
    JsLet bs -> JsLet (map (\(Tuple id mb) -> Tuple id (map goExpr mb)) bs)
    JsExprStmt e -> JsExprStmt (goExpr e)
    JsReturn mb -> JsReturn (map goExpr mb)
    JsIf c t f -> JsIf (goExpr c) (map goStmt t) (map goStmt f)
    JsWhile c b -> JsWhile (goExpr c) (map goStmt b)
    JsFor r ->
      let
        forShad = Set.insert r.initIdent case r.endIdent of
          Just (Tuple eid _) -> Set.singleton eid
          Nothing -> Set.empty
        w' = filterShadowed (Set.union forShad (declaredInStmts r.body)) wrappers
      in
        JsFor r
          { initExpr = goExpr r.initExpr
          , endIdent = map (\(Tuple id e) -> Tuple id (goExpr e)) r.endIdent
          , cond = rewriteExprWrappers w' mutated r.cond
          , step = rewriteExprWrappers w' mutated r.step
          , body = map (rewriteStmtWrappers w' mutated) r.body
          }
    JsForIn r ->
      let
        w' = filterShadowed (Set.insert r.keyIdent (declaredInStmts r.body)) wrappers
      in
        JsForIn r { objExpr = goExpr r.objExpr, body = map (rewriteStmtWrappers w' mutated) r.body }
    JsLabeled l b -> JsLabeled l (map goStmt b)
    other -> other

  goExpr = rewriteExprWrappers wrappers mutated

rewriteExprWrappers :: Map JsIdent WrapperKind -> Set JsIdent -> JsExpr -> JsExpr
rewriteExprWrappers wrappers mutated = goExpr
  where
  goExpr expr = case expr of
    JsCall _ _ -> case tryUnwrapCall wrappers mutated expr of
      Just rewritten -> goExpr rewritten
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
      let
        w' = filterShadowed (Set.union (Set.fromFoldable ps) (declaredInStmts b)) wrappers
      in
        JsArrow ps (map (rewriteStmtWrappers w' mutated) b)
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

tryUnwrapCall :: Map JsIdent WrapperKind -> Set JsIdent -> JsExpr -> Maybe JsExpr
tryUnwrapCall wrappers mutated expr =
  let
    Tuple head stages = peelCallStages expr
  in
    case head of
      JsVar (Qualified Nothing fnId) -> case Map.lookup fnId wrappers of
        Just (PureForward params target prefix _)
          | Just argVals <- matchUnaryStages (Array.length params) stages ->
              Just (JsCall target (map JsArrayVal (prefix <> argVals)))
          | k <- Array.length stages
          , k > 0 && k < Array.length params
          , Just argVals <- matchUnaryStages k stages
          , all (isImmutablePureExpr mutated) argVals
          , remParams <- Array.drop k params
          , used <-
              foldl (\s e -> Set.union s (localRefsInExpr e)) (localRefsInExpr target)
                (prefix <> argVals)
          , all (\p -> not (Set.member p used)) remParams ->
              let
                call = JsCall target
                  ( map JsArrayVal
                      (prefix <> argVals <> map (JsVar <<< Qualified Nothing) remParams)
                  )
              in
                Just (foldr (\p b -> JsArrow [ p ] [ JsReturn (Just b) ]) call remParams)
        Just (PureThunk params body _)
          | Array.length stages == Array.length params + 1
          , Just { init: argStages, last: [] } <- Array.unsnoc stages
          , Just argVals <- matchUnaryStages (Array.length params) argStages ->
              Just (JsCall (JsArrow [] (bindArgsSafe mutated params argVals body)) [])
          | Array.length stages == Array.length params
          , not (Array.null params)
          , Just argVals <- matchUnaryStages (Array.length params) stages
          , all (isImmutablePureExpr mutated) argVals ->
              Just (JsArrow [] (bindArgsSafe mutated params argVals body))
        _ -> Nothing
      _ -> Nothing

-- | Inline single-use non-escaping nullary thunk `const t = () => body;` directly
-- | at its sole `t()` call site as `(() => body)()` when no free variable of
-- | `body` is shadowed in `rest`.
sinkPureThunks :: Array JsStmt -> Array JsStmt
sinkPureThunks stmts = go 0 []
  where
  len = Array.length stmts

  go ix acc
    | ix >= len = acc
    | otherwise = case Array.index stmts ix of
        Nothing -> acc
        Just stmt@(JsConst bs)
          | [ Tuple thunkId (JsArrow [] body) ] <- NEA.toArray bs
          , rest <- Array.drop (ix + 1) stmts
          , countLocalRefsStmts thunkId body == 0
          , countLocalRefsStmts thunkId acc == 0
          , countLocalRefsStmts thunkId rest == 1
          , onlyNullaryCalls thunkId rest
          , freeVars <- localRefsInStmts body
          , Set.isEmpty (Set.intersection freeVars (allBoundInStmts rest)) ->
              acc <> sinkPureThunks (replaceNullaryCalls thunkId (JsCall (JsArrow [] body) []) rest)
          | otherwise -> go (ix + 1) (Array.snoc acc stmt)
        Just stmt -> go (ix + 1) (Array.snoc acc stmt)

onlyNullaryCalls :: JsIdent -> Array JsStmt -> Boolean
onlyNullaryCalls target = all checkStmt
  where
  checkStmt = case _ of
    JsConst bs -> all (\(Tuple _ e) -> checkExpr e) bs
    JsLet bs -> all (\(Tuple _ mb) -> maybe true checkExpr mb) bs
    JsExprStmt e -> checkExpr e
    JsReturn Nothing -> true
    JsReturn (Just e) -> checkExpr e
    JsIf c t f -> checkExpr c && all checkStmt t && all checkStmt f
    JsWhile c b -> checkExpr c && all checkStmt b
    JsFor r -> checkExpr r.initExpr && checkExpr r.cond && checkExpr r.step && all checkStmt r.body
    JsForIn r -> checkExpr r.objExpr && all checkStmt r.body
    JsLabeled _ b -> all checkStmt b
    _ -> true

  checkExpr = case _ of
    JsCall (JsVar (Qualified Nothing id)) [] | id == target -> true
    JsVar (Qualified Nothing id) | id == target -> false
    JsRuntimeCall _ args -> all checkExpr args
    JsIntrinsic _ args -> all checkExpr args
    JsArray es -> all (checkExpr <<< arrE) es
    JsObject es -> all (checkExpr <<< objE) es
    JsProp e _ -> checkExpr e
    JsIndex a b -> checkExpr a && checkExpr b
    JsCall fn args -> checkExpr fn && all (checkExpr <<< arrE) args
    JsNew fn args -> checkExpr fn && all (checkExpr <<< arrE) args
    JsArrow ps b -> Array.elem target ps || all checkStmt b
    JsUnary _ e -> checkExpr e
    JsBinary _ a b -> checkExpr a && checkExpr b
    JsTernary c t f -> checkExpr c && checkExpr t && checkExpr f
    JsAssign a b -> checkExpr a && checkExpr b
    JsSeq es -> all checkExpr es
    JsPure e -> checkExpr e
    JsComment _ e -> checkExpr e
    _ -> true

replaceNullaryCalls :: JsIdent -> JsExpr -> Array JsStmt -> Array JsStmt
replaceNullaryCalls target repl = map rwStmt
  where
  rwStmt = case _ of
    JsConst bs -> JsConst (map (\(Tuple id e) -> Tuple id (rwExpr e)) bs)
    JsLet bs -> JsLet (map (\(Tuple id mb) -> Tuple id (map rwExpr mb)) bs)
    JsExprStmt e -> JsExprStmt (rwExpr e)
    JsReturn mb -> JsReturn (map rwExpr mb)
    JsIf c t f -> JsIf (rwExpr c) (map rwStmt t) (map rwStmt f)
    JsWhile c b -> JsWhile (rwExpr c) (map rwStmt b)
    JsFor r -> JsFor r
      { initExpr = rwExpr r.initExpr
      , endIdent = map (\(Tuple id e) -> Tuple id (rwExpr e)) r.endIdent
      , cond = rwExpr r.cond
      , step = rwExpr r.step
      , body = map rwStmt r.body
      }
    JsForIn r -> JsForIn r { objExpr = rwExpr r.objExpr, body = map rwStmt r.body }
    JsLabeled l b -> JsLabeled l (map rwStmt b)
    other -> other

  rwExpr = case _ of
    JsCall (JsVar (Qualified Nothing id)) [] | id == target -> repl
    JsRuntimeCall h args -> JsRuntimeCall h (map rwExpr args)
    JsIntrinsic op args -> JsIntrinsic op (map rwExpr args)
    JsArray es -> JsArray (map rwArr es)
    JsObject es -> JsObject (map rwObj es)
    JsProp e p -> JsProp (rwExpr e) p
    JsIndex a b -> JsIndex (rwExpr a) (rwExpr b)
    JsCall fn args -> JsCall (rwExpr fn) (map rwArr args)
    JsNew fn args -> JsNew (rwExpr fn) (map rwArr args)
    JsArrow ps b -> if Array.elem target ps then JsArrow ps b else JsArrow ps (map rwStmt b)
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

arrE :: JsArrayElem -> JsExpr
arrE = case _ of
  JsArrayVal e -> e
  JsArraySpread e -> e

objE :: JsObjElem -> JsExpr
objE = case _ of
  JsObjProp _ e -> e
  JsObjSpread e -> e
