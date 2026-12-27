-- | Escape and write-type analysis for `Purjs.JsPass.IntArrayOpt`.
-- | Identifies:
-- | 1. Top-level helper function parameters that are strictly index-only
-- |    Int32-safe (`p[i]` reads, Int32 `p[i] = v` writes, `p.length`, and
-- |    forwarding to other index-only same-module or cross-module helpers).
-- | 2. Local `Data.Array.replicateImpl(len, JsInt init)` buffers that never
-- |    escape except optionally via `.slice(...)` or a final-use ternary
-- |    `cond ? arr : arr.slice(...)` (converted to `$runtime.i32SliceToArray`)
-- |    or index-only same-module / cross-module helpers.
module Purjs.JsPass.IntArrayOpt.Analyze
  ( TopArrow
  , SafeParamMap
  , ExtSafeMap
  , collectTopArrows
  , computeSafeHelperParams
  , collectNonIntLocals
  , isLocalIntArraySafe
  , isInt32WriteSafe
  , matchReplicateInt
  , isSliceCallOf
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
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsIntrinsicOp(..)
  , JsObjElem(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  )
import Purjs.JsPass.AstUtil (countLocalRefsStmts, mutatedVarsInStmts)
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))

type TopArrow =
  { ident :: JsIdent
  , params :: Array JsIdent
  , body :: Array JsStmt
  }

type SafeParamMap = Map JsIdent (Set Int)

type ExtSafeMap = Map (Qualified JsIdent) (Set Int)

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

-- | Compute the greatest fixpoint of `(topArrow, paramIdx)` pairs where the
-- | parameter is never reassigned and only used for indexing, Int32 writes,
-- | `.length`, and forwarding to other safe same-module or cross-module helpers.
computeSafeHelperParams :: ExtSafeMap -> Map JsIdent TopArrow -> SafeParamMap
computeSafeHelperParams extSafe arrows =
  let
    initMap = map
      ( \a ->
          if Array.null a.params then Set.empty
          else Set.fromFoldable (Array.range 0 (Array.length a.params - 1))
      )
      arrows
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
      nonInts = collectNonIntLocals arrow.body
      kept = Set.filter
        ( \ix -> case Array.index arrow.params ix of
            Nothing -> false
            Just pid ->
              not (Set.member pid mutated)
                && isLocalIntArraySafe false extSafe cur nonInts pid arrow.body
        )
        prevSet
    in
      if Set.isEmpty kept then Nothing else Just kept

-- | Match `$m$Data_$$Array.replicateImpl(lenExpr, JsInt initVal)` or its
-- | immediate fresh-copy thaw `$m$Data_$$Array.replicateImpl(lenExpr, JsInt initVal).slice()`.
-- | Matches ONLY raw `JsInt` (never `JsComment` enum tags or floats).
matchReplicateInt :: JsExpr -> Maybe { lenExpr :: JsExpr, initVal :: Int }
matchReplicateInt = case _ of
  JsCall (JsProp inner "slice") [] -> matchReplicateInt inner
  JsCall
    (JsVar (Qualified (Just (ModuleName "Data.Array")) (JsUserIdent (Ident "replicateImpl"))))
    [ JsArrayVal lenExpr, JsArrayVal (JsInt initVal) ] ->
    Just { lenExpr, initVal }
  _ -> Nothing

-- | True when `expr` is `target.slice(...)` with at most 2 value arguments.
isSliceCallOf :: JsIdent -> JsExpr -> Boolean
isSliceCallOf target = case _ of
  JsCall (JsProp (JsVar (Qualified Nothing id)) "slice") args ->
    id == target && Array.length args <= 2 && all isValElem args
  _ -> false

-- | Collect local variable identifiers initialized or assigned with an obviously
-- | non-Int32 expression (floats, strings, booleans, objects, arrays, arrows).
collectNonIntLocals :: Array JsStmt -> Set JsIdent
collectNonIntLocals = foldl stepStmt Set.empty
  where
  stepStmt acc = case _ of
    JsConst bs ->
      foldl (\s (Tuple id e) -> if isObviouslyNonInt e then Set.insert id s else s) acc
        (NonEmptyArray.toArray bs)
    JsLet bs ->
      foldl
        ( \s (Tuple id mb) -> case mb of
            Just e | isObviouslyNonInt e -> Set.insert id s
            _ -> s
        )
        acc
        (NonEmptyArray.toArray bs)
    JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) rhs)
      | isObviouslyNonInt rhs -> Set.insert id acc
    JsIf _ t f -> Set.union (collectNonIntLocals t) (Set.union acc (collectNonIntLocals f))
    JsWhile _ b -> Set.union acc (collectNonIntLocals b)
    JsFor r -> Set.union acc (collectNonIntLocals r.body)
    JsForIn r -> Set.union acc (collectNonIntLocals r.body)
    JsLabeled _ b -> Set.union acc (collectNonIntLocals b)
    _ -> acc

isObviouslyNonInt :: JsExpr -> Boolean
isObviouslyNonInt = case _ of
  JsNumber _ -> true
  JsString _ -> true
  JsBool _ -> true
  JsNull -> true
  JsUndefined -> true
  JsObject _ -> true
  JsArray _ -> true
  JsArrow _ _ -> true
  JsNew _ _ -> true
  JsBinary JsDiv _ _ -> true
  JsBinary JsAdd _ _ -> true
  JsBinary JsSub _ _ -> true
  JsBinary JsMul _ _ -> true
  JsBinary JsRem _ _ -> true
  JsBinary JsZshr _ (JsInt 0) -> true
  JsUnary JsNot _ -> true
  JsUnary JsNegate _ -> true
  JsUnary JsTypeof _ -> true
  JsComment _ e -> isObviouslyNonInt e
  _ -> false

-- | Sound check that writing `rhs` into an `Int32Array` preserves exact value
-- | semantics (rejects floats, strings, booleans, objects, arrays, unsigned
-- | `>>> 0`, uncoerced float arithmetic, and non-Int local variables).
isInt32WriteSafe :: Set JsIdent -> JsExpr -> Boolean
isInt32WriteSafe nonIntLocals = go
  where
  go = case _ of
    JsInt _ -> true
    JsComment _ e -> go e
    JsVar (Qualified Nothing id) -> not (Set.member id nonIntLocals)
    JsVar (Qualified (Just _) _) -> false
    JsUnary JsBitNot _ -> true
    JsBinary JsBitOr _ _ -> true
    JsBinary JsBitAnd _ _ -> true
    JsBinary JsBitXor _ _ -> true
    JsBinary JsShl _ _ -> true
    JsBinary JsShr _ _ -> true
    JsBinary JsZshr _ (JsInt k) -> k >= 1 && k <= 31
    JsProp (JsVar (Qualified Nothing id)) "length" -> not (Set.member id nonIntLocals)
    JsIndex (JsVar (Qualified Nothing arrId)) _ -> not (Set.member arrId nonIntLocals)
    JsCall (JsProp (JsGlobal "Math") "imul") _ -> true
    JsRuntimeCall "intDiv" _ -> true
    JsRuntimeCall "intMod" _ -> true
    JsRuntimeCall "fail" _ -> true
    JsIntrinsic JsCharToCode _ -> true
    JsIntrinsic JsStrCharCodeAt _ -> true
    JsTernary _ t f -> go t && go f
    _ -> false

checkTernarySlice :: (JsExpr -> Boolean) -> JsIdent -> JsExpr -> JsExpr -> JsExpr -> Boolean
checkTernarySlice checkE target c t f =
  checkE c
    &&
      ( (isTargetVar t && isSliceCallOf target f && checkE f)
          || (isSliceCallOf target t && checkE t && isTargetVar f)
      )
  where
  isTargetVar = case _ of
    JsVar (Qualified Nothing id) -> id == target
    _ -> false

-- | True when every use of `target` in `stmts` is valid for an `Int32Array`.
isLocalIntArraySafe
  :: Boolean -> ExtSafeMap -> SafeParamMap -> Set JsIdent -> JsIdent -> Array JsStmt -> Boolean
isLocalIntArraySafe allowSlice extSafe safeHelpers nonIntLocals target stmts =
  checkBlock false stmts
  where
  checkE = checkExprSafe allowSlice extSafe safeHelpers nonIntLocals target
  isSliceTern = checkTernarySlice checkE target

  checkBlock hasLater bs = go 0 (Array.length bs)
    where
    go ix len
      | ix >= len = true
      | otherwise = case Array.index bs ix of
          Nothing -> true
          Just stmt ->
            let
              laterRef = hasLater || countLocalRefsStmts target (Array.drop (ix + 1) bs) > 0
            in
              checkStmt laterRef stmt && go (ix + 1) len

  checkStmt laterRef = case _ of
    JsConst bs
      | allowSlice && not laterRef
      , [ Tuple _ (JsTernary c t f) ] <- NonEmptyArray.toArray bs
      , isSliceTern c t f -> true
    JsConst bs -> all (\(Tuple _ e) -> checkE e) (NonEmptyArray.toArray bs)
    JsLet bs ->
      all
        ( \(Tuple _ mb) -> case mb of
            Just e -> checkE e
            Nothing -> true
        )
        (NonEmptyArray.toArray bs)
    JsExprStmt e -> checkE e
    JsReturn Nothing -> true
    JsReturn (Just (JsTernary c t f)) | allowSlice && not laterRef && isSliceTern c t f -> true
    JsReturn (Just e) -> checkE e
    JsIf c t f -> checkE c && checkBlock laterRef t && checkBlock laterRef f
    JsWhile c b -> checkE c && checkBlock true b
    JsFor r ->
      checkE r.initExpr && maybeEnd r.endIdent && checkE r.cond && checkE r.step
        && checkBlock true r.body
    JsForIn r -> checkE r.objExpr && checkBlock true r.body
    JsLabeled _ b -> checkBlock laterRef b
    _ -> true

  maybeEnd = case _ of
    Nothing -> true
    Just (Tuple _ e) -> checkE e

checkExprSafe
  :: Boolean -> ExtSafeMap -> SafeParamMap -> Set JsIdent -> JsIdent -> JsExpr -> Boolean
checkExprSafe allowSlice extSafe safeHelpers nonIntLocals target = go
  where
  go = case _ of
    JsVar (Qualified Nothing id) | id == target -> false
    JsProp (JsVar (Qualified Nothing id)) "length" | id == target -> true
    JsIndex (JsVar (Qualified Nothing id)) idx | id == target -> go idx
    JsAssign (JsIndex (JsVar (Qualified Nothing id)) idx) rhs | id == target ->
      isInt32WriteSafe nonIntLocals rhs && go idx && go rhs
    JsCall (JsProp (JsVar (Qualified Nothing id)) "slice") args | id == target ->
      allowSlice && Array.length args <= 2 && all isValElem args && all (go <<< arrElemE) args
    JsCall (JsVar (Qualified Nothing callee)) args
      | Just safeIdxSet <- Map.lookup callee safeHelpers ->
          checkHelperArgs safeIdxSet args
    JsCall (JsVar q@(Qualified (Just _) _)) args
      | Just safeIdxSet <- Map.lookup q extSafe ->
          checkHelperArgs safeIdxSet args
    JsArrow params body ->
      Array.elem target params || countLocalRefsStmts target body == 0
    JsRuntimeCall _ args -> all go args
    JsIntrinsic _ args -> all go args
    JsArray es -> all (go <<< arrElemE) es
    JsObject es -> all (go <<< objElemE) es
    JsProp e _ -> go e
    JsIndex x y -> go x && go y
    JsCall fn args -> go fn && all (go <<< arrElemE) args
    JsNew fn args -> go fn && all (go <<< arrElemE) args
    JsUnary _ e -> go e
    JsBinary _ x y -> go x && go y
    JsTernary c t f -> go c && go t && go f
    JsAssign x y -> go x && go y
    JsSeq es -> all go es
    JsPure e -> go e
    JsComment _ e -> go e
    _ -> true

  checkHelperArgs safeIdxSet args =
    ( foldl
        ( \st el ->
            let
              ok1 = case el of
                JsArrayVal (JsVar (Qualified Nothing id)) | id == target ->
                  Set.member st.ix safeIdxSet
                _ -> go (arrElemE el)
            in
              { ix: st.ix + 1, ok: st.ok && ok1 }
        )
        { ix: 0, ok: true }
        args
    ).ok

isValElem :: JsArrayElem -> Boolean
isValElem = case _ of
  JsArrayVal _ -> true
  JsArraySpread _ -> false

arrElemE :: JsArrayElem -> JsExpr
arrElemE = case _ of
  JsArrayVal e -> e
  JsArraySpread e -> e

objElemE :: JsObjElem -> JsExpr
objElemE = case _ of
  JsObjProp _ e -> e
  JsObjSpread e -> e
