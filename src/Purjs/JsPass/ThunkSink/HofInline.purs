-- | Local higher-order callback function inlining for `Purjs.JsPass.ThunkSink`.
-- | Inlines small/medium non-recursive local HOFs (`const hof = (cb, ...) => body`)
-- | when every call is saturated, call count <= 4, and at least one call passes
-- | a function/arrow argument, unlocking callback beta-reduction and buffer unboxing.
module Purjs.JsPass.ThunkSink.HofInline
  ( inlineLocalHofs
  , bindArgsSafe
  , peelCallStages
  , matchUnaryStages
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NEA
import Data.Foldable (all, any, foldl)
import Data.Maybe (Maybe(..), maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..), fst)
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
  , localRefsInExpr
  , localRefsInStmts
  , substStmts
  )
import Purjs.JsPass.IifeSimplify.BetaReduce (extractPlainArgs)
import Purjs.JsPass.Scope (allBoundInStmts, disjointRenderedNames, pickFresh, renameCollidingDecls)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

inlineLocalHofs :: Set JsIdent -> Array JsStmt -> Array JsStmt
inlineLocalHofs mutated stmts = go 0 []
  where
  len = Array.length stmts
  localFns = collectLocalFnIds stmts

  go ix acc
    | ix >= len = acc
    | otherwise = case Array.index stmts ix of
        Nothing -> acc
        Just stmt@(JsConst bs)
          | [ Tuple fnId (JsArrow params body) ] <- NEA.toArray bs
          , not (Array.null params)
          , rest <- Array.drop (ix + 1) stmts
          , countLocalRefsStmts fnId body == 0
          , countLocalRefsStmts fnId acc == 0
          , stmtSize body <= 64
          , calls <- countLocalRefsStmts fnId rest
          , calls >= 1 && calls <= 4
          , hasCalledParam params body
          , onlySaturatedHofCalls fnId (Array.length params) rest
          , hasArrowOrFnArg localFns fnId rest
          , freeVars <-
              Set.difference (localRefsInStmts body)
                (Set.union (Set.fromFoldable params) (allBoundInStmts body))
          , boundRest <- allBoundInStmts rest
          , disjointRenderedNames (Set.singleton fnId) boundRest
          , disjointRenderedNames freeVars boundRest
          , Set.isEmpty (Set.intersection freeVars mutated) ->
              let
                replaced = replaceHofCalls mutated fnId params body rest
              in
                acc <> inlineLocalHofs mutated replaced
          | otherwise -> go (ix + 1) (Array.snoc acc stmt)
        Just stmt -> go (ix + 1) (Array.snoc acc stmt)

bindArgsSafe :: Set JsIdent -> Array JsIdent -> Array JsExpr -> Array JsStmt -> Array JsStmt
bindArgsSafe mutated params args body0 =
  let
    argRefs = foldl (\s e -> Set.union s (localRefsInExpr e)) Set.empty args
    used0 = Set.unions
      [ Set.fromFoldable params, argRefs, allBoundInStmts body0, localRefsInStmts body0 ]
    step acc (Tuple p a) = case a of
      JsVar (Qualified Nothing v)
        | not (Set.member v mutated) && not (Set.member v (allBoundInStmts acc.body)) ->
            acc { body = substStmts p a acc.body }
      _ ->
        let
          Tuple p' b' =
            if not (Set.member p acc.forb) then Tuple p acc.body
            else
              let
                fresh = pickFresh acc.used (identToString p <> "$t")
              in
                Tuple fresh (substStmts p (JsVar (Qualified Nothing fresh)) acc.body)
        in
          { forb: Set.insert p' acc.forb
          , used: Set.insert p' acc.used
          , binds: Array.snoc acc.binds (JsConst (NEA.singleton (Tuple p' a)))
          , body: b'
          }
    res = foldl step { forb: argRefs, used: used0, binds: [], body: body0 } (Array.zip params args)
  in
    res.binds <> renameCollidingDecls res.forb res.used res.body

collectLocalFnIds :: Array JsStmt -> Set JsIdent
collectLocalFnIds = foldl step Set.empty
  where
  step acc = case _ of
    JsConst bs -> foldl
      ( \s (Tuple id e) -> case e of
          JsArrow _ _ -> Set.insert id s
          _ -> s
      )
      acc
      (NEA.toArray bs)
    _ -> acc

stmtSize :: Array JsStmt -> Int
stmtSize = foldl (\a s -> a + one s) 0
  where
  one = case _ of
    JsIf _ t f -> 1 + stmtSize t + stmtSize f
    JsWhile _ b -> 1 + stmtSize b
    JsFor r -> 1 + stmtSize r.body
    JsForIn r -> 1 + stmtSize r.body
    JsLabeled _ b -> 1 + stmtSize b
    JsSwitch _ cases def ->
      1 + foldl (\a (Tuple _ b) -> a + stmtSize b) (stmtSize def) cases
    _ -> 1

hasCalledParam :: Array JsIdent -> Array JsStmt -> Boolean
hasCalledParam params = any checkStmt
  where
  pSet = Set.fromFoldable params
  checkStmt = case _ of
    JsConst bs -> any (\(Tuple _ e) -> checkExpr e) bs
    JsLet bs -> any
      ( \(Tuple _ mb) -> case mb of
          Nothing -> false
          Just e -> checkExpr e
      )
      bs
    JsExprStmt e -> checkExpr e
    JsReturn (Just e) -> checkExpr e
    JsIf c t f -> checkExpr c || any checkStmt t || any checkStmt f
    JsWhile c b -> checkExpr c || any checkStmt b
    JsFor r -> checkExpr r.initExpr || checkExpr r.cond || checkExpr r.step || any checkStmt r.body
    JsForIn r -> checkExpr r.objExpr || any checkStmt r.body
    JsLabeled _ b -> any checkStmt b
    JsSwitch scrut cases def ->
      checkExpr scrut
        || any (\(Tuple k b) -> checkExpr k || any checkStmt b) cases
        || any checkStmt def
    _ -> false

  checkExpr = case _ of
    JsCall (JsVar (Qualified Nothing id)) _ | Set.member id pSet -> true
    JsCall fn args -> checkExpr fn || any (checkExpr <<< arrE) args
    JsNew fn args -> checkExpr fn || any (checkExpr <<< arrE) args
    JsRuntimeCall _ args -> any checkExpr args
    JsIntrinsic _ args -> any checkExpr args
    JsArray es -> any (checkExpr <<< arrE) es
    JsObject es -> any (checkExpr <<< objE) es
    JsProp e _ -> checkExpr e
    JsIndex a b -> checkExpr a || checkExpr b
    JsArrow ps b -> any checkStmt b && not (all (\p -> Array.elem p ps) params)
    JsUnary _ e -> checkExpr e
    JsBinary _ a b -> checkExpr a || checkExpr b
    JsTernary c t f -> checkExpr c || checkExpr t || checkExpr f
    JsAssign a b -> checkExpr a || checkExpr b
    JsSeq es -> any checkExpr es
    JsPure e -> checkExpr e
    JsComment _ e -> checkExpr e
    _ -> false

onlySaturatedHofCalls :: JsIdent -> Int -> Array JsStmt -> Boolean
onlySaturatedHofCalls target arity = all checkStmt
  where
  checkStmt = case _ of
    JsConst bs -> all (\(Tuple _ e) -> checkExpr e) bs
    JsLet bs -> all
      ( \(Tuple _ mb) -> case mb of
          Nothing -> true
          Just e -> checkExpr e
      )
      bs
    JsExprStmt e -> checkExpr e
    JsReturn Nothing -> true
    JsReturn (Just e) -> checkExpr e
    JsIf c t f -> checkExpr c && all checkStmt t && all checkStmt f
    JsWhile c b -> checkExpr c && all checkStmt b
    JsFor r ->
      checkExpr r.initExpr && maybe true (\(Tuple _ e) -> checkExpr e) r.endIdent
        &&
          ( r.initIdent == target || map fst r.endIdent == Just target
              || (checkExpr r.cond && checkExpr r.step && all checkStmt r.body)
          )
    JsForIn r -> checkExpr r.objExpr && (r.keyIdent == target || all checkStmt r.body)
    JsLabeled _ b -> all checkStmt b
    JsSwitch scrut cases def ->
      checkExpr scrut
        && all (\(Tuple k b) -> checkExpr k && all checkStmt b) cases
        && all checkStmt def
    _ -> true

  checkExpr = case _ of
    JsCall (JsVar (Qualified Nothing id)) args
      | id == target -> case extractPlainArgs args of
          Just vals -> Array.length vals == arity && all checkExpr vals
          Nothing -> false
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

hasArrowOrFnArg :: Set JsIdent -> JsIdent -> Array JsStmt -> Boolean
hasArrowOrFnArg localFns target = any checkStmt
  where
  isFnArg = case _ of
    JsArrayVal (JsArrow _ _) -> true
    JsArrayVal (JsVar (Qualified Nothing id)) -> Set.member id localFns
    _ -> false

  checkStmt = case _ of
    JsConst bs -> any (\(Tuple _ e) -> checkExpr e) bs
    JsLet bs -> any
      ( \(Tuple _ mb) -> case mb of
          Nothing -> false
          Just e -> checkExpr e
      )
      bs
    JsExprStmt e -> checkExpr e
    JsReturn (Just e) -> checkExpr e
    JsIf c t f -> checkExpr c || any checkStmt t || any checkStmt f
    JsWhile c b -> checkExpr c || any checkStmt b
    JsFor r -> checkExpr r.initExpr || checkExpr r.cond || checkExpr r.step || any checkStmt r.body
    JsForIn r -> checkExpr r.objExpr || any checkStmt r.body
    JsLabeled _ b -> any checkStmt b
    JsSwitch scrut cases def ->
      checkExpr scrut
        || any (\(Tuple k b) -> checkExpr k || any checkStmt b) cases
        || any checkStmt def
    _ -> false

  checkExpr = case _ of
    JsCall (JsVar (Qualified Nothing id)) args
      | id == target -> any isFnArg args || any (checkExpr <<< arrE) args
    JsCall fn args -> checkExpr fn || any (checkExpr <<< arrE) args
    JsNew fn args -> checkExpr fn || any (checkExpr <<< arrE) args
    JsRuntimeCall _ args -> any checkExpr args
    JsIntrinsic _ args -> any checkExpr args
    JsArray es -> any (checkExpr <<< arrE) es
    JsObject es -> any (checkExpr <<< objE) es
    JsProp e _ -> checkExpr e
    JsIndex a b -> checkExpr a || checkExpr b
    JsArrow ps b -> not (Array.elem target ps) && any checkStmt b
    JsUnary _ e -> checkExpr e
    JsBinary _ a b -> checkExpr a || checkExpr b
    JsTernary c t f -> checkExpr c || checkExpr t || checkExpr f
    JsAssign a b -> checkExpr a || checkExpr b
    JsSeq es -> any checkExpr es
    JsPure e -> checkExpr e
    JsComment _ e -> checkExpr e
    _ -> false

replaceHofCalls
  :: Set JsIdent -> JsIdent -> Array JsIdent -> Array JsStmt -> Array JsStmt -> Array JsStmt
replaceHofCalls mutated target params body = map rwStmt
  where
  rwStmt = case _ of
    JsConst bs -> JsConst (map (\(Tuple id e) -> Tuple id (rwExpr e)) bs)
    JsLet bs -> JsLet (map (\(Tuple id mb) -> Tuple id (map rwExpr mb)) bs)
    JsExprStmt e -> JsExprStmt (rwExpr e)
    JsReturn mb -> JsReturn (map rwExpr mb)
    JsIf c t f -> JsIf (rwExpr c) (map rwStmt t) (map rwStmt f)
    JsWhile c b -> JsWhile (rwExpr c) (map rwStmt b)
    JsFor r -> rwFor target rwExpr rwStmt r
    JsForIn r -> JsForIn r
      { objExpr = rwExpr r.objExpr
      , body = if r.keyIdent == target then r.body else map rwStmt r.body
      }
    JsLabeled l b -> JsLabeled l (map rwStmt b)
    JsSwitch scrut cases def ->
      JsSwitch (rwExpr scrut)
        (map (\(Tuple k b) -> Tuple (rwExpr k) (map rwStmt b)) cases)
        (map rwStmt def)
    other -> other

  rwExpr = case _ of
    JsCall (JsVar (Qualified Nothing id)) args
      | id == target
      , Just vals <- extractPlainArgs args ->
          JsCall (JsArrow [] (bindArgsSafe mutated params (map rwExpr vals) body)) []
    JsRuntimeCall h args -> JsRuntimeCall h (map rwExpr args)
    JsIntrinsic op args -> JsIntrinsic op (map rwExpr args)
    JsArray es -> JsArray (map (mapArrE rwExpr) es)
    JsObject es -> JsObject (map (mapObjE rwExpr) es)
    JsProp e p -> JsProp (rwExpr e) p
    JsIndex a b -> JsIndex (rwExpr a) (rwExpr b)
    JsCall fn args -> JsCall (rwExpr fn) (map (mapArrE rwExpr) args)
    JsNew fn args -> JsNew (rwExpr fn) (map (mapArrE rwExpr) args)
    JsArrow ps b -> if Array.elem target ps then JsArrow ps b else JsArrow ps (map rwStmt b)
    JsUnary op e -> JsUnary op (rwExpr e)
    JsBinary op a b -> JsBinary op (rwExpr a) (rwExpr b)
    JsTernary c t f -> JsTernary (rwExpr c) (rwExpr t) (rwExpr f)
    JsAssign a b -> JsAssign (rwExpr a) (rwExpr b)
    JsSeq es -> JsSeq (map rwExpr es)
    JsPure e -> JsPure (rwExpr e)
    JsComment l e -> JsComment l (rwExpr e)
    other -> other

rwFor
  :: JsIdent
  -> (JsExpr -> JsExpr)
  -> (JsStmt -> JsStmt)
  -> { initIdent :: JsIdent
     , initExpr :: JsExpr
     , endIdent :: Maybe (Tuple JsIdent JsExpr)
     , cond :: JsExpr
     , step :: JsExpr
     , body :: Array JsStmt
     }
  -> JsStmt
rwFor target rwExpr rwStmt r =
  let
    shadowed = r.initIdent == target || map fst r.endIdent == Just target
  in
    JsFor r
      { initExpr = rwExpr r.initExpr
      , endIdent = map (\(Tuple id e) -> Tuple id (rwExpr e)) r.endIdent
      , cond = if shadowed then r.cond else rwExpr r.cond
      , step = if shadowed then r.step else rwExpr r.step
      , body = if shadowed then r.body else map rwStmt r.body
      }

mapArrE :: (JsExpr -> JsExpr) -> JsArrayElem -> JsArrayElem
mapArrE f = case _ of
  JsArrayVal e -> JsArrayVal (f e)
  JsArraySpread e -> JsArraySpread (f e)

mapObjE :: (JsExpr -> JsExpr) -> JsObjElem -> JsObjElem
mapObjE f = case _ of
  JsObjProp k e -> JsObjProp k (f e)
  JsObjSpread e -> JsObjSpread (f e)

arrE :: JsArrayElem -> JsExpr
arrE = case _ of
  JsArrayVal e -> e
  JsArraySpread e -> e

objE :: JsObjElem -> JsExpr
objE = case _ of
  JsObjProp _ e -> e
  JsObjSpread e -> e

peelCallStages :: JsExpr -> Tuple JsExpr (Array (Array JsExpr))
peelCallStages = go []
  where
  go acc = case _ of
    JsCall fn args | Just vals <- extractPlainArgs args -> go (Array.cons vals acc) fn
    other -> Tuple other acc

matchUnaryStages :: Int -> Array (Array JsExpr) -> Maybe (Array JsExpr)
matchUnaryStages expected stages
  | Array.length stages /= expected = Nothing
  | otherwise = go 0 []
      where
      go i acc
        | i >= expected = Just acc
        | otherwise = case Array.index stages i of
            Just [ v ] -> go (i + 1) (Array.snoc acc v)
            _ -> Nothing
