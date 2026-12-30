-- | Ternary record/product scalarization for `Purjs.JsPass.ProductDeforest`.
-- | Eliminates short-lived record allocations in `const r = cond ? { k1: e1, k2: e2 } : alt`
-- | when `r` never escapes and is only accessed via own-key field projections `r.k`.
module Purjs.JsPass.ProductDeforest.Ternary
  ( matchTernaryRecordScalarize
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all, foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..), fst)
import Purjs.JsAst
  ( JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  , identToString
  )
import Purjs.JsPass.AstUtil
  ( isPureExpr
  , localRefsInExpr
  , localRefsInStmts
  )
import Purjs.JsPass.Scope (allBoundInStmts, disjointRenderedNames, pickFresh)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type ScalarOps =
  { onlySafe :: JsIdent -> Map String JsExpr -> Array JsStmt -> Boolean
  , countReads :: JsIdent -> Array JsStmt -> Map String Int
  , rewriteReads :: JsIdent -> Map String JsExpr -> Array JsStmt -> Array JsStmt
  }

matchTernaryRecordScalarize
  :: ScalarOps -> JsStmt -> Array JsStmt -> Maybe (Array JsStmt)
matchTernaryRecordScalarize ops stmt rest = case stmt of
  JsConst bs | [ Tuple id (JsTernary cond rhsT rhsF) ] <- NonEmptyArray.toArray bs ->
    case extractClosedObj rhsT, extractClosedObj rhsF of
      Just pairsT, Just pairsF
        | sameKeys pairsT pairsF ->
            scalarizeBoth ops id cond pairsT pairsF rest
      Just pairsT, Nothing ->
        scalarizeOneSide ops id cond true pairsT rhsF rest
      Nothing, Just pairsF ->
        scalarizeOneSide ops id cond false pairsF rhsT rest
      _, _ -> Nothing
  _ -> Nothing

extractClosedObj :: JsExpr -> Maybe (Array (Tuple String JsExpr))
extractClosedObj = case _ of
  JsObject elems
    | not (Array.null elems) && Array.length elems <= 6 ->
        let
          pairs = Array.mapMaybe
            ( case _ of
                JsObjProp k e -> Just (Tuple k e)
                JsObjSpread _ -> Nothing
            )
            elems
        in
          if Array.length pairs == Array.length elems then Just pairs else Nothing
  _ -> Nothing

sameKeys :: Array (Tuple String JsExpr) -> Array (Tuple String JsExpr) -> Boolean
sameKeys a b =
  Array.length a == Array.length b
    && Array.sort (map fst a) == Array.sort (map fst b)

scalarizeBoth
  :: ScalarOps
  -> JsIdent
  -> JsExpr
  -> Array (Tuple String JsExpr)
  -> Array (Tuple String JsExpr)
  -> Array JsStmt
  -> Maybe (Array JsStmt)
scalarizeBoth ops id cond pairsT pairsF rest =
  let
    fieldMapT = Map.fromFoldable pairsT
    fieldMapF = Map.fromFoldable pairsF
    counts = ops.countReads id rest
    usedPairs = Array.filter (\(Tuple k _) -> Map.member k counts) pairsT
    unusedPure =
      all (\(Tuple k e) -> Map.member k counts || isPureExpr e) pairsT
        && all (\(Tuple k e) -> Map.member k counts || isPureExpr e) pairsF
  in
    if
      not (Array.null usedPairs) && unusedPure
        && disjointRenderedNames (Set.singleton id) (allBoundInStmts rest)
        && ops.onlySafe id fieldMapT rest then
      let
        used = Set.unions
          [ allBoundInStmts rest
          , localRefsInStmts rest
          , localRefsInExpr cond
          , foldl (\s (Tuple _ e) -> Set.union s (localRefsInExpr e)) Set.empty pairsT
          , foldl (\s (Tuple _ e) -> Set.union s (localRefsInExpr e)) Set.empty pairsF
          ]
        { vars, repl } = allocFieldVars used id (map fst usedPairs)
      in
        map
          ( \neLets ->
              [ JsLet neLets
              , JsIf cond (mkObjAssigns fieldMapT vars) (mkObjAssigns fieldMapF vars)
              ] <> ops.rewriteReads id repl rest
          )
          (NonEmptyArray.fromArray (map (\v -> Tuple v.varId Nothing) vars))
    else Nothing

scalarizeOneSide
  :: ScalarOps
  -> JsIdent
  -> JsExpr
  -> Boolean
  -> Array (Tuple String JsExpr)
  -> JsExpr
  -> Array JsStmt
  -> Maybe (Array JsStmt)
scalarizeOneSide ops id cond objOnThen pairs alt rest =
  let
    fieldMap = Map.fromFoldable pairs
    counts = ops.countReads id rest
    usedPairs = Array.filter (\(Tuple k _) -> Map.member k counts) pairs
    unusedPure = all (\(Tuple k e) -> Map.member k counts || isPureExpr e) pairs
  in
    if
      not (Array.null usedPairs) && unusedPure
        && disjointRenderedNames (Set.singleton id) (allBoundInStmts rest)
        && ops.onlySafe id fieldMap rest then
      let
        used0 = Set.unions
          [ allBoundInStmts rest
          , localRefsInStmts rest
          , localRefsInExpr cond
          , localRefsInExpr alt
          , foldl (\s (Tuple _ e) -> Set.union s (localRefsInExpr e)) Set.empty pairs
          ]
        altId = pickFresh used0 (identToString id <> "$alt")
        { vars, repl } = allocFieldVars (Set.insert altId used0) id (map fst usedPairs)
      in
        map
          ( \neLets ->
              let
                letDecl = JsLet neLets
                objStmts = mkObjAssigns fieldMap vars
                ifStmt = mkOneSideIf cond objOnThen objStmts altId alt vars
              in
                [ letDecl, ifStmt ] <> ops.rewriteReads id repl rest
          )
          (NonEmptyArray.fromArray (map (\v -> Tuple v.varId Nothing) vars))
    else Nothing

mkObjAssigns
  :: Map String JsExpr
  -> Array { key :: String, varId :: JsIdent }
  -> Array JsStmt
mkObjAssigns fieldMap = map \v ->
  JsExprStmt
    ( JsAssign (JsVar (Qualified Nothing v.varId))
        ( case Map.lookup v.key fieldMap of
            Just e -> e
            Nothing -> JsUndefined
        )
    )

-- | Build the branch statement for one-sided ternary record scalarization.
-- | Never eagerly dereferences literal `undefined`/`null` (e.g. from
-- | `MaybeDeforest.ScalarSplit`), and guards arbitrary `alt` expressions
-- | against nullish values so dead branches never throw spurious `TypeError`.
mkOneSideIf
  :: JsExpr
  -> Boolean
  -> Array JsStmt
  -> JsIdent
  -> JsExpr
  -> Array { key :: String, varId :: JsIdent }
  -> JsStmt
mkOneSideIf cond objOnThen objStmts altId alt vars
  | alt == JsUndefined || alt == JsNull =
      if objOnThen then JsIf cond objStmts []
      else JsIf (JsUnary JsNot cond) objStmts []
  | otherwise =
      let
        altRef = JsVar (Qualified Nothing altId)
        nonNullCond = JsBinary JsAnd
          (JsBinary JsNotEq altRef JsUndefined)
          (JsBinary JsNotEq altRef JsNull)
        assignStmts = map
          (\v -> JsExprStmt (JsAssign (JsVar (Qualified Nothing v.varId)) (JsProp altRef v.key)))
          vars
        altStmts =
          [ JsConst (NonEmptyArray.singleton (Tuple altId alt))
          , JsIf nonNullCond assignStmts []
          ]
      in
        if objOnThen then JsIf cond objStmts altStmts
        else JsIf cond altStmts objStmts

allocFieldVars
  :: Set JsIdent
  -> JsIdent
  -> Array String
  -> { vars :: Array { key :: String, varId :: JsIdent }, repl :: Map String JsExpr }
allocFieldVars used0 id keys =
  let
    res = foldl
      ( \acc k ->
          let
            v = pickFresh acc.used (identToString id <> "$t" <> show acc.ix)
          in
            { ix: acc.ix + 1
            , used: Set.insert v acc.used
            , vars: Array.snoc acc.vars { key: k, varId: v }
            , repl: Map.insert k (JsVar (Qualified Nothing v)) acc.repl
            }
      )
      { ix: 0, used: used0, vars: [], repl: Map.empty }
      keys
  in
    { vars: res.vars, repl: res.repl }
