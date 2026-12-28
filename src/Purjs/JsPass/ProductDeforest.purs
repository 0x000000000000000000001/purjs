-- | General short-lived product/record deforestation:
-- | Eliminates local `const p = $Ctor(e1, e2, ...)` (e.g. `Data_Tuple.$Tuple`)
-- | or closed `const p = { k1: e1, k2: e2, ... }` bindings when `p` never escapes
-- | its block and is only read via field projections (`p._1`, `p._2`, `p.k1`).
-- | Non-atomic fields read more than once, mutable-dependent reads, or impure
-- | fields are hoisted into single-evaluation `const` bindings at `p`'s original
-- | position to preserve exact evaluation order and snapshot semantics.
module Purjs.JsPass.ProductDeforest
  ( run
  , runOpt
  ) where

import Prelude

import Control.Alternative ((<|>))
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
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsObjElem(..)
  , JsStmt(..)
  , identToString
  )
import Purjs.JsAst.Names (isCtorHelperName)
import Purjs.JsPass.AstUtil
  ( isImmutablePureExpr
  , isPureExpr
  , isSimpleAtom
  , localRefsInExpr
  , localRefsInStmt
  , localRefsInStmts
  , mapArrayOpt
  , mapBlocksBottomUpOpt
  , mapExprsBottomUpOpt
  , mutatedVarsInStmts
  )
import Purjs.JsPass.ProductDeforest.Spread (matchPureObjSpreadAlias, simplifyObjSpreadsOpt)
import Purjs.JsPass.ProductDeforest.Ternary (matchTernaryRecordScalarize)
import Purjs.JsPass.Scope (allBoundInStmts, pickFresh)
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))

run :: Array JsStmt -> Array JsStmt
run stmts = fromMaybe stmts (runOpt stmts)

runOpt :: Array JsStmt -> Maybe (Array JsStmt)
runOpt stmts = case stepOpt stmts of
  Nothing -> Nothing
  Just s1 -> Just (fromMaybe s1 (stepOpt s1))
  where
  stepOpt s =
    let
      topMut = foldl
        ( \acc stmt -> case stmt of
            JsLet bs -> foldl (\a (Tuple id _) -> Set.insert id a) acc bs
            _ -> acc
        )
        Set.empty
        s
      runTopOpt stmt =
        let
          mutated = Set.union topMut (mutatedVarsInStmts [ stmt ])
          m1 = mapBlocksBottomUpOpt false (rewriteBlockOpt mutated) [ stmt ]
          s1 = fromMaybe [ stmt ] m1
          m2 = mapExprsBottomUpOpt simplifyObjSpreadsOpt s1
        in
          case m1, m2 of
            Nothing, Nothing -> Nothing
            _, Just [ s' ] -> Just s'
            Just [ s' ], Nothing -> Just s'
            _, _ -> Nothing
    in
      mapArrayOpt runTopOpt s

rewriteBlockOpt :: Set JsIdent -> Array JsStmt -> Maybe (Array JsStmt)
rewriteBlockOpt mutated stmts =
  if not (Array.any isCandidateConst stmts) then Nothing
  else go 0 false [] Set.empty
  where
  len = Array.length stmts

  go ix changed acc accRefs
    | ix >= len = if changed then Just acc else Nothing
    | otherwise = case Array.index stmts ix of
        Nothing -> if changed then Just acc else Nothing
        Just stmt -> case candidateConstId stmt of
          Nothing -> go (ix + 1) changed (Array.snoc acc stmt)
            (Set.union accRefs (localRefsInStmt stmt))
          Just id
            | Set.member id accRefs ->
                go (ix + 1) changed (Array.snoc acc stmt) (Set.union accRefs (localRefsInStmt stmt))
            | otherwise ->
                let
                  rest = Array.drop (ix + 1) stmts
                  ops =
                    { onlySafe: onlySafeFieldReads mutated false
                    , countReads: countFieldReads
                    , rewriteReads: rewriteFieldReads false
                    }
                  mbRewritten =
                    matchPureObjSpreadAlias stmt rest
                      <|> matchTernaryRecordScalarize ops stmt rest
                      <|> tryDeforestProduct mutated stmt rest
                in
                  case mbRewritten of
                    Just rewritten ->
                      Just (acc <> fromMaybe rewritten (rewriteBlockOpt mutated rewritten))
                    Nothing ->
                      go (ix + 1) changed (Array.snoc acc stmt)
                        (Set.union accRefs (localRefsInStmt stmt))

isCandidateConst :: JsStmt -> Boolean
isCandidateConst stmt = case candidateConstId stmt of
  Just _ -> true
  Nothing -> false

candidateConstId :: JsStmt -> Maybe JsIdent
candidateConstId = case _ of
  JsConst bs | [ Tuple id rhs ] <- NonEmptyArray.toArray bs -> case rhs of
    JsObject _ -> Just id
    JsTernary _ (JsObject _) _ -> Just id
    JsTernary _ _ (JsObject _) -> Just id
    JsCall (JsVar (Qualified _ (JsGenIdent ctorName))) args
      | isCtorHelperName ctorName && not (Array.null args) -> Just id
    _ -> Nothing
  _ -> Nothing

tryDeforestProduct :: Set JsIdent -> JsStmt -> Array JsStmt -> Maybe (Array JsStmt)
tryDeforestProduct mutated stmt rest = case matchProductBind stmt of
  Just (Tuple id fieldList) ->
    let
      fieldMap = Map.fromFoldable fieldList
    in
      if onlySafeFieldReads mutated true id fieldMap rest then
        let
          counts = countFieldReads id rest
          innerBound = allBoundInStmts rest
          fieldRefs = foldl (\s (Tuple _ e) -> Set.union s (localRefsInExpr e)) Set.empty fieldList
          initUsed = Set.unions [ innerBound, localRefsInStmts rest, fieldRefs ]
          prepared = foldl
            ( \a (Tuple k e) ->
                let
                  cnt = maybe 0 identity (Map.lookup k counts)
                  captured =
                    not (Set.isEmpty (Set.intersection innerBound (localRefsInExpr e)))
                in
                  if cnt == 0 then
                    if isPureExpr e then a
                    else a { prefix = Array.snoc a.prefix (JsExprStmt e) }
                  else if not captured && cnt == 1 && isImmutablePureExpr mutated e then
                    a { repl = Map.insert k e a.repl }
                  else
                    let
                      tmp = pickFresh a.used (identToString id <> "$p" <> show a.idx)
                    in
                      { idx: a.idx + 1
                      , used: Set.insert tmp a.used
                      , prefix: Array.snoc a.prefix
                          (JsConst (NonEmptyArray.singleton (Tuple tmp e)))
                      , repl: Map.insert k (JsVar (Qualified Nothing tmp)) a.repl
                      }
            )
            { idx: 0, used: initUsed, prefix: [], repl: Map.empty :: Map String JsExpr }
            fieldList
        in
          Just (prepared.prefix <> rewriteFieldReads true id prepared.repl rest)
      else Nothing
  Nothing -> Nothing

-- | Match `const id = $Ctor(e1, e2, ...)` (product constructor without tag) or
-- | `const id = { k1: e1, k2: e2, ... }` (closed object literal without spreads).
matchProductBind :: JsStmt -> Maybe (Tuple JsIdent (Array (Tuple String JsExpr)))
matchProductBind = case _ of
  JsConst bs | [ Tuple id rhs ] <- NonEmptyArray.toArray bs -> case rhs of
    JsCall (JsVar (Qualified _ (JsGenIdent ctorName))) args
      | isCtorHelperName ctorName
      , not (Array.null args)
      , Just vals <- traverseVals args ->
          -- Distinguish tagged sum constructors (first arg is `JsComment _ (JsInt _)`)
          -- from untagged product constructors (e.g. `$Tuple(a, b)` -> `_1`, `_2`).
          case Array.head vals of
            Just (JsComment _ (JsInt _)) ->
              let
                restFields = Array.drop 1 vals
                pairs = Array.cons (Tuple "tag" (maybe (JsInt 0) identity (Array.head vals)))
                  (mapWithIndex (\i e -> Tuple ("_" <> show (i + 1)) e) restFields)
              in
                Just (Tuple id pairs)
            _ ->
              Just (Tuple id (mapWithIndex (\i e -> Tuple ("_" <> show (i + 1)) e) vals))
    JsObject elems | not (Array.null elems) -> do
      pairs <- traverseProps elems
      Just (Tuple id pairs)
    _ -> Nothing
  _ -> Nothing

traverseVals :: Array JsArrayElem -> Maybe (Array JsExpr)
traverseVals elems =
  let
    vals = Array.mapMaybe
      ( case _ of
          JsArrayVal v -> Just v
          _ -> Nothing
      )
      elems
  in
    if Array.length vals == Array.length elems then Just vals else Nothing

traverseProps :: Array JsObjElem -> Maybe (Array (Tuple String JsExpr))
traverseProps elems =
  let
    pairs = Array.mapMaybe
      ( case _ of
          JsObjProp k v -> Just (Tuple k v)
          _ -> Nothing
      )
      elems
  in
    if Array.length pairs == Array.length elems then Just pairs else Nothing

arrElemE :: JsArrayElem -> JsExpr
arrElemE = case _ of
  JsArrayVal e -> e
  JsArraySpread e -> e

objElemE :: JsObjElem -> JsExpr
objElemE = case _ of
  JsObjProp _ e -> e
  JsObjSpread e -> e

onlySafeFieldReads
  :: Set JsIdent -> Boolean -> JsIdent -> Map String JsExpr -> Array JsStmt -> Boolean
onlySafeFieldReads mutated allowNothing target fieldMap = all checkStmt
  where
  checkStmt = case _ of
    JsConst bs -> all (\(Tuple _ e) -> checkExpr e) bs
    JsLet bs -> all (\(Tuple _ mb) -> maybe true checkExpr mb) bs
    JsExprStmt e -> checkExpr e
    JsReturn Nothing -> true
    JsReturn (Just e) -> checkExpr e
    JsIf c t f -> checkExpr c && all checkStmt t && all checkStmt f
    JsWhile c b -> checkExpr c && all checkStmt b
    JsFor r ->
      checkExpr r.initExpr && maybe true (\(Tuple _ e) -> checkExpr e) r.endIdent
        && checkExpr r.cond
        && checkExpr r.step
        && all checkStmt r.body
    JsForIn r -> checkExpr r.objExpr && (r.keyIdent == target || all checkStmt r.body)
    JsLabeled _ b -> all checkStmt b
    _ -> true

  checkExpr = case _ of
    JsAssign (JsProp (JsVar (Qualified Nothing id)) _) _ | id == target -> false
    JsProp (JsVar (Qualified Nothing id)) prop | id == target -> Map.member prop fieldMap
    JsBinary op (JsVar (Qualified Nothing id)) e
      | allowNothing && id == target && (op == JsEq || op == JsNotEq) && isNothingExpr e -> true
    JsBinary op e (JsVar (Qualified Nothing id))
      | allowNothing && id == target && (op == JsEq || op == JsNotEq) && isNothingExpr e -> true
    JsVar (Qualified Nothing id) | id == target -> false
    JsRuntimeCall _ args -> all checkExpr args
    JsIntrinsic _ args -> all checkExpr args
    JsArray elems -> all (checkExpr <<< arrElemE) elems
    JsObject elems -> all (checkExpr <<< objElemE) elems
    JsProp e _ -> checkExpr e
    JsIndex a b -> checkExpr a && checkExpr b
    JsCall fn args -> checkExpr fn && all (checkExpr <<< arrElemE) args
    JsNew fn args -> checkExpr fn && all (checkExpr <<< arrElemE) args
    -- Do not substitute across inner arrows if any field could be impure or mutable.
    JsArrow params body ->
      if Array.elem target params then true
      else
        all (\e -> isSimpleAtom e && isImmutablePureExpr mutated e)
          (Array.fromFoldable (Map.values fieldMap)) && all checkStmt body
    JsUnary _ e -> checkExpr e
    JsBinary _ a b -> checkExpr a && checkExpr b
    JsTernary c t f -> checkExpr c && checkExpr t && checkExpr f
    JsAssign a b -> checkExpr a && checkExpr b
    JsSeq es -> all checkExpr es
    JsPure e -> checkExpr e
    JsComment _ e -> checkExpr e
    _ -> true

countFieldReads :: JsIdent -> Array JsStmt -> Map String Int
countFieldReads target = foldl countStmt Map.empty
  where
  merge = Map.unionWith (+)

  countStmt acc = case _ of
    JsConst bs -> foldl (\m (Tuple _ e) -> merge m (countExpr e)) acc bs
    JsLet bs -> foldl (\m (Tuple _ mb) -> maybe m (\e -> merge m (countExpr e)) mb) acc bs
    JsExprStmt e -> merge acc (countExpr e)
    JsReturn (Just e) -> merge acc (countExpr e)
    JsIf c t f -> merge acc
      (merge (countExpr c) (merge (countFieldReads target t) (countFieldReads target f)))
    JsWhile c b -> merge acc (merge (countExpr c) (countFieldReads target b))
    JsFor r ->
      merge acc
        $ merge (countExpr r.initExpr)
        $ merge (maybe Map.empty (\(Tuple _ e) -> countExpr e) r.endIdent)
        $ merge (countExpr r.cond) (merge (countExpr r.step) (countFieldReads target r.body))
    JsForIn r ->
      merge acc $
        merge (countExpr r.objExpr)
          (if r.keyIdent == target then Map.empty else countFieldReads target r.body)
    JsLabeled _ b -> merge acc (countFieldReads target b)
    _ -> acc

  countExpr = case _ of
    JsProp (JsVar (Qualified Nothing id)) prop | id == target -> Map.singleton prop 1
    JsRuntimeCall _ args -> foldl (\m e -> merge m (countExpr e)) Map.empty args
    JsIntrinsic _ args -> foldl (\m e -> merge m (countExpr e)) Map.empty args
    JsArray elems -> foldl (\m el -> merge m (countExpr (arrElemE el))) Map.empty elems
    JsObject elems -> foldl (\m el -> merge m (countExpr (objElemE el))) Map.empty elems
    JsProp e _ -> countExpr e
    JsIndex a b -> merge (countExpr a) (countExpr b)
    JsCall fn args -> foldl (\m el -> merge m (countExpr (arrElemE el))) (countExpr fn) args
    JsNew fn args -> foldl (\m el -> merge m (countExpr (arrElemE el))) (countExpr fn) args
    JsArrow params body ->
      if Array.elem target params then Map.empty else countFieldReads target body
    JsUnary _ e -> countExpr e
    JsBinary _ a b -> merge (countExpr a) (countExpr b)
    JsTernary c t f -> merge (countExpr c) (merge (countExpr t) (countExpr f))
    JsAssign a b -> merge (countExpr a) (countExpr b)
    JsSeq es -> foldl (\m e -> merge m (countExpr e)) Map.empty es
    JsPure e -> countExpr e
    JsComment _ e -> countExpr e
    _ -> Map.empty

rewriteFieldReads :: Boolean -> JsIdent -> Map String JsExpr -> Array JsStmt -> Array JsStmt
rewriteFieldReads allowNothing target repl = map rwStmt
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
    JsForIn r -> JsForIn r
      { objExpr = rwExpr r.objExpr
      , body = if r.keyIdent == target then r.body else map rwStmt r.body
      }
    JsLabeled l b -> JsLabeled l (map rwStmt b)
    other -> other

  rwExpr = case _ of
    JsProp (JsVar (Qualified Nothing id)) prop
      | id == target, Just e <- Map.lookup prop repl -> e
    JsBinary op a b
      | allowNothing, Just b' <- rewriteNothingCmp target op a b -> b'
    JsRuntimeCall h args -> JsRuntimeCall h (map rwExpr args)
    JsIntrinsic op args -> JsIntrinsic op (map rwExpr args)
    JsArray elems -> JsArray (map rwArr elems)
    JsObject elems -> JsObject (map rwObj elems)
    JsProp e p -> JsProp (rwExpr e) p
    JsIndex a b -> JsIndex (rwExpr a) (rwExpr b)
    JsCall fn args -> JsCall (rwExpr fn) (map rwArr args)
    JsNew fn args -> JsNew (rwExpr fn) (map rwArr args)
    JsArrow params body ->
      if Array.elem target params then JsArrow params body else JsArrow params (map rwStmt body)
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

isNothingExpr :: JsExpr -> Boolean
isNothingExpr = case _ of
  JsVar (Qualified (Just (ModuleName "Data.Maybe")) (JsUserIdent (Ident "Nothing"))) -> true
  _ -> false

rewriteNothingCmp :: JsIdent -> JsBinaryOp -> JsExpr -> JsExpr -> Maybe JsExpr
rewriteNothingCmp target op a b = case op of
  JsNotEq | isTargetNothing a b || isTargetNothing b a -> Just (JsBool true)
  JsEq | isTargetNothing a b || isTargetNothing b a -> Just (JsBool false)
  _ -> Nothing
  where
  isTargetNothing x y = case x of
    JsVar (Qualified Nothing id) | id == target -> isNothingExpr y
    _ -> false
