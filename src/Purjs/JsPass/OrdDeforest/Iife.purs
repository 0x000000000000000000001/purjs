-- | Expression-position Ord IIFE deforestation helper for `Purjs.JsPass.OrdDeforest`.
-- | Rewrites single-use `(() => { if ($c === 0) ... })()` consumers of primitive
-- | `ord<Prim>.compare(a)(b)` into direct IEEE-754-safe ternary/branch expressions
-- | (e.g. `Data.Ord.min`, `max`, `clamp`, and non-tail `case compare x y of`).
module Purjs.JsPass.OrdDeforest.Iife
  ( replaceOrdIifeInStmts
  , mutatedInBlock
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..))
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
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type ReplaceResult a = { count :: Int, value :: a }

replaceOrdIifeInStmts
  :: (Array JsStmt -> Maybe JsExpr)
  -> Array JsStmt
  -> { count :: Int, stmts :: Array JsStmt }
replaceOrdIifeInStmts matchIife =
  foldl step { count: 0, stmts: [] }
  where
  step acc stmt =
    let
      r = rwStmt matchIife stmt
    in
      { count: acc.count + r.count, stmts: Array.snoc acc.stmts r.value }

rwStmt :: (Array JsStmt -> Maybe JsExpr) -> JsStmt -> ReplaceResult JsStmt
rwStmt matchIife = case _ of
  JsConst bs ->
    let
      r = rwBinds matchIife (NonEmptyArray.toArray bs)
    in
      { count: r.count
      , value: case NonEmptyArray.fromArray r.value of
          Just ne -> JsConst ne
          Nothing -> JsConst bs
      }
  JsLet bs ->
    let
      r = rwLetBinds matchIife (NonEmptyArray.toArray bs)
    in
      { count: r.count
      , value: case NonEmptyArray.fromArray r.value of
          Just ne -> JsLet ne
          Nothing -> JsLet bs
      }
  JsExprStmt e ->
    let
      r = rwExpr matchIife e
    in
      { count: r.count, value: JsExprStmt r.value }
  JsReturn (Just e) ->
    let
      r = rwExpr matchIife e
    in
      { count: r.count, value: JsReturn (Just r.value) }
  JsIf c t f ->
    let
      rc = rwExpr matchIife c
    in
      { count: rc.count, value: JsIf rc.value t f }
  JsFor r ->
    let
      ri = rwExpr matchIife r.initExpr
      re = case r.endIdent of
        Nothing -> { count: 0, value: Nothing }
        Just (Tuple id e) -> mapRes (Just <<< Tuple id) (rwExpr matchIife e)
    in
      { count: ri.count + re.count
      , value: JsFor r { initExpr = ri.value, endIdent = re.value }
      }
  other -> { count: 0, value: other }

rwLetBinds
  :: (Array JsStmt -> Maybe JsExpr)
  -> Array (Tuple JsIdent (Maybe JsExpr))
  -> ReplaceResult (Array (Tuple JsIdent (Maybe JsExpr)))
rwLetBinds matchIife = foldl
  ( \acc (Tuple id mb) -> case mb of
      Nothing -> acc { value = Array.snoc acc.value (Tuple id Nothing) }
      Just e ->
        let
          r = rwExpr matchIife e
        in
          { count: acc.count + r.count, value: Array.snoc acc.value (Tuple id (Just r.value)) }
  )
  { count: 0, value: [] }

rwBinds
  :: (Array JsStmt -> Maybe JsExpr)
  -> Array (Tuple JsIdent JsExpr)
  -> ReplaceResult (Array (Tuple JsIdent JsExpr))
rwBinds matchIife = foldl
  ( \acc (Tuple id e) ->
      let
        r = rwExpr matchIife e
      in
        { count: acc.count + r.count, value: Array.snoc acc.value (Tuple id r.value) }
  )
  { count: 0, value: [] }

rwExpr :: (Array JsStmt -> Maybe JsExpr) -> JsExpr -> ReplaceResult JsExpr
rwExpr matchIife expr = case expr of
  JsCall (JsArrow [] body) []
    | Just replacement <- matchIife body ->
        { count: 1, value: replacement }
  JsBinary op a b -> rwPair (\x y -> JsBinary op x y) a b
  JsUnary op a -> rwOne (JsUnary op) a
  JsTernary c t f ->
    let
      rc = rwExpr matchIife c
      rt = rwExpr matchIife t
      rf = rwExpr matchIife f
    in
      { count: rc.count + rt.count + rf.count, value: JsTernary rc.value rt.value rf.value }
  JsCall fn args ->
    let
      rf = rwExpr matchIife fn
      ra = rwArr matchIife args
    in
      { count: rf.count + ra.count, value: JsCall rf.value ra.value }
  JsArray args -> mapRes JsArray (rwArr matchIife args)
  JsObject props -> mapRes JsObject (rwObj matchIife props)
  JsAssign a b -> rwPair JsAssign a b
  JsProp e p -> rwOne (\x -> JsProp x p) e
  JsIndex a b -> rwPair JsIndex a b
  _ -> { count: 0, value: expr }
  where
  rwOne f a = mapRes f (rwExpr matchIife a)
  rwPair f a b =
    let
      ra = rwExpr matchIife a
      rb = rwExpr matchIife b
    in
      { count: ra.count + rb.count, value: f ra.value rb.value }

mapRes :: forall a b. (a -> b) -> ReplaceResult a -> ReplaceResult b
mapRes f r = { count: r.count, value: f r.value }

rwArr
  :: (Array JsStmt -> Maybe JsExpr) -> Array JsArrayElem -> ReplaceResult (Array JsArrayElem)
rwArr matchIife = foldl
  ( \acc el -> case el of
      JsArrayVal e -> step acc JsArrayVal (rwExpr matchIife e)
      JsArraySpread e -> step acc JsArraySpread (rwExpr matchIife e)
  )
  { count: 0, value: [] }
  where
  step acc wrap r = { count: acc.count + r.count, value: Array.snoc acc.value (wrap r.value) }

rwObj
  :: (Array JsStmt -> Maybe JsExpr) -> Array JsObjElem -> ReplaceResult (Array JsObjElem)
rwObj matchIife = foldl
  ( \acc el -> case el of
      JsObjProp k e -> step acc (JsObjProp k) (rwExpr matchIife e)
      JsObjSpread e -> step acc JsObjSpread (rwExpr matchIife e)
  )
  { count: 0, value: [] }
  where
  step acc wrap r = { count: acc.count + r.count, value: Array.snoc acc.value (wrap r.value) }

mutatedInBlock :: Array JsStmt -> Set JsIdent
mutatedInBlock = foldl step Set.empty
  where
  step acc = case _ of
    JsLet bs -> foldl (\s (Tuple id _) -> Set.insert id s) acc bs
    JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) _) -> Set.insert id acc
    JsIf _ t f -> Set.union acc (Set.union (mutatedInBlock t) (mutatedInBlock f))
    JsWhile _ b -> Set.union acc (mutatedInBlock b)
    JsFor r -> Set.insert r.initIdent (Set.union acc (mutatedInBlock r.body))
    JsForIn r -> Set.insert r.keyIdent (Set.union acc (mutatedInBlock r.body))
    JsLabeled _ b -> Set.union acc (mutatedInBlock b)
    _ -> acc
