-- | Push-only string-builder escape analysis for `Purjs.JsPass.StringBuilderOpt`.
-- | Identifies:
-- | 1. Top-level helper function parameters that are strictly push-only string
-- |    buffers (only discarded `p.push(...)` and forwarding to other push-only
-- |    same-module helpers; never indexed, popped, measured, or escaped).
-- | 2. Local `const out = []` buffers whose uses are strictly discarded
-- |    `out.push(...)`, `out.join("")`, and forwarding to push-only same-module
-- |    helpers, distinguishing purely local builders (`let out = ""`) from
-- |    helper-passed builders (`const out = { v: "" }`).
module Purjs.JsPass.StringBuilderOpt.Analyze
  ( TopArrow
  , PushParamMap
  , BuilderSummary
  , collectTopArrows
  , computePushOnlyParams
  , analyzeLocalBuilder
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all, foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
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
import Purjs.JsPass.AstUtil (countLocalRefsExpr, countLocalRefsStmts, mutatedVarsInStmts)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type TopArrow =
  { ident :: JsIdent
  , params :: Array JsIdent
  , body :: Array JsStmt
  }

type PushParamMap = Map JsIdent (Set Int)

type BuilderSummary =
  { ok :: Boolean
  , usesJoin :: Boolean
  , usesPush :: Boolean
  , usesHelper :: Boolean
  }

collectTopArrows :: Array JsStmt -> Map JsIdent TopArrow
collectTopArrows = foldl step Map.empty
  where
  step acc = case _ of
    JsConst bs ->
      foldl
        ( \m (Tuple id e) -> case e of
            JsArrow params body -> Map.insert id { ident: id, params, body } m
            _ -> m
        )
        acc
        (NonEmptyArray.toArray bs)
    _ -> acc

-- | Compute the greatest fixpoint of `(topArrow, paramIdx)` pairs where `param`
-- | is never reassigned and only used via discarded `param.push(...)` or passed
-- | to another push-only same-module helper parameter.
computePushOnlyParams :: Map JsIdent TopArrow -> PushParamMap
computePushOnlyParams arrows =
  let
    initMap = map (\a -> Set.fromFoldable (Array.range 0 (Array.length a.params - 1))) arrows
  in
    fixpoint 8 initMap
  where
  fixpoint rem cur
    | rem <= 0 = cur
    | otherwise =
        let
          next = Map.mapMaybeWithKey (refineArrow cur) arrows
        in
          if next == cur then cur else fixpoint (rem - 1) next

  refineArrow cur fnId arrow =
    let
      prevSet = fromMaybe Set.empty (Map.lookup fnId cur)
      mutated = mutatedVarsInStmts arrow.body
      kept = Set.filter
        ( \ix -> case Array.index arrow.params ix of
            Nothing -> false
            Just pid ->
              not (Set.member pid mutated)
                && (analyzeLocalBuilder false cur pid arrow.body).ok
        )
        prevSet
    in
      if Set.isEmpty kept then Nothing else Just kept

emptySummary :: BuilderSummary
emptySummary = { ok: true, usesJoin: false, usesPush: false, usesHelper: false }

failSummary :: BuilderSummary
failSummary = { ok: false, usesJoin: false, usesPush: false, usesHelper: false }

mergeSummary :: BuilderSummary -> BuilderSummary -> BuilderSummary
mergeSummary a b =
  { ok: a.ok && b.ok
  , usesJoin: a.usesJoin || b.usesJoin
  , usesPush: a.usesPush || b.usesPush
  , usesHelper: a.usesHelper || b.usesHelper
  }

-- | Analyze all uses of `target` in `stmts`. When `allowJoin` is true, permits
-- | `target.join("")` (for local allocation sites); when false (for helper params),
-- | forbids `.join("")` so helper params remain strictly write-only sinks.
analyzeLocalBuilder :: Boolean -> PushParamMap -> JsIdent -> Array JsStmt -> BuilderSummary
analyzeLocalBuilder allowJoin pushHelpers target stmts = foldl stepStmt emptySummary stmts
  where
  subBlock bs = analyzeLocalBuilder allowJoin pushHelpers target bs
  stepE = analyzeExpr allowJoin pushHelpers target

  stepStmt acc stmt
    | not acc.ok = acc
    | otherwise = case stmt of
        JsExprStmt (JsCall (JsProp (JsVar (Qualified Nothing id)) "push") args)
          | id == target ->
              if not (Array.null args) && all (isValidPushArg target) args then
                foldl (\a el -> stepE a (arrElemE el)) (acc { usesPush = true }) args
              else failSummary
        JsConst bs -> foldl (\a (Tuple _ e) -> stepE a e) acc (NonEmptyArray.toArray bs)
        JsLet bs ->
          foldl
            ( \a (Tuple _ mb) -> case mb of
                Just e -> stepE a e
                Nothing -> a
            )
            acc
            (NonEmptyArray.toArray bs)
        JsExprStmt e -> stepE acc e
        JsReturn Nothing -> acc
        JsReturn (Just e) -> stepE acc e
        JsIf c t f -> mergeSummary (mergeSummary (stepE acc c) (subBlock t)) (subBlock f)
        JsWhile c b -> mergeSummary (stepE acc c) (subBlock b)
        JsFor r ->
          let
            a1 = stepE acc r.initExpr
            a2 = case r.endIdent of
              Nothing -> a1
              Just (Tuple _ e) -> stepE a1 e
            a3 = stepE (stepE a2 r.cond) r.step
          in
            mergeSummary a3 (subBlock r.body)
        JsForIn r -> mergeSummary (stepE acc r.objExpr) (subBlock r.body)
        JsLabeled _ b -> mergeSummary acc (subBlock b)
        _ -> acc

analyzeExpr :: Boolean -> PushParamMap -> JsIdent -> BuilderSummary -> JsExpr -> BuilderSummary
analyzeExpr allowJoin pushHelpers target acc expr
  | not acc.ok = acc
  | otherwise =
      case expr of
        JsVar (Qualified Nothing id) | id == target -> failSummary
        JsCall (JsProp (JsVar (Qualified Nothing id)) "join") [ JsArrayVal (JsString "") ]
          | id == target ->
              if allowJoin then acc { usesJoin = true } else failSummary
        JsCall (JsVar (Qualified Nothing callee)) args
          | Just safeIdxSet <- Map.lookup callee pushHelpers ->
              checkHelperArgs safeIdxSet args acc
        JsArrow params body ->
          if Array.elem target params || countLocalRefsStmts target body == 0 then acc
          else failSummary
        JsRuntimeCall _ args -> foldl go acc args
        JsIntrinsic _ args -> foldl go acc args
        JsArray es -> foldl (\a el -> go a (arrElemE el)) acc es
        JsObject es -> foldl (\a el -> go a (objElemE el)) acc es
        JsProp e _ -> go acc e
        JsIndex x y -> go (go acc x) y
        JsCall fn args -> foldl (\a el -> go a (arrElemE el)) (go acc fn) args
        JsNew fn args -> foldl (\a el -> go a (arrElemE el)) (go acc fn) args
        JsUnary _ e -> go acc e
        JsBinary _ x y -> go (go acc x) y
        JsTernary c t f -> go (go (go acc c) t) f
        JsAssign x y -> go (go acc x) y
        JsSeq es -> foldl go acc es
        JsPure e -> go acc e
        JsComment _ e -> go acc e
        _ -> acc
      where
      go = analyzeExpr allowJoin pushHelpers target

      checkHelperArgs safeIdxSet args acc0 =
        ( foldl
            ( \st el ->
                let
                  next = case el of
                    JsArrayVal (JsVar (Qualified Nothing id)) | id == target ->
                      if Set.member st.ix safeIdxSet then st.acc { usesHelper = true }
                      else failSummary
                    _ -> go st.acc (arrElemE el)
                in
                  { ix: st.ix + 1, acc: next }
            )
            { ix: 0, acc: acc0 }
            args
        ).acc

isValidPushArg :: JsIdent -> JsArrayElem -> Boolean
isValidPushArg target = case _ of
  JsArrayVal e -> not (isObviouslyNonString e) && countLocalRefsExpr target e == 0
  JsArraySpread _ -> false

isObviouslyNonString :: JsExpr -> Boolean
isObviouslyNonString = case _ of
  JsNull -> true
  JsUndefined -> true
  JsInt _ -> true
  JsNumber _ -> true
  JsBool _ -> true
  JsObject _ -> true
  JsArray _ -> true
  JsArrow _ _ -> true
  JsNew _ _ -> true
  JsComment _ e -> isObviouslyNonString e
  _ -> false

arrElemE :: JsArrayElem -> JsExpr
arrElemE = case _ of
  JsArrayVal e -> e
  JsArraySpread e -> e

objElemE :: JsObjElem -> JsExpr
objElemE = case _ of
  JsObjProp _ e -> e
  JsObjSpread e -> e
