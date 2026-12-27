-- | Statement/expression rewriter and monomorphic `$i32` helper cloner for
-- | `Purjs.JsPass.IntArrayOpt`.
module Purjs.JsPass.IntArrayOpt.Rewrite
  ( CloneReq
  , CloneState
  , emptyCloneState
  , rewriteStmtsWithSet
  , materializeClones
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.String as String
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  , identToString
  )
import Purjs.JsPass.AstUtil (declaredInStmts)
import Purjs.JsPass.IntArrayOpt.Analyze (SafeParamMap, TopArrow, isSliceCallOf)
import Purjs.JsPass.Scope (pickFresh)
import Purjs.RuntimeNames as RN
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type CloneReq = { cloneId :: JsIdent, origId :: JsIdent, i32Idxs :: Set Int }

type CloneState =
  { clones :: Map String JsIdent
  , queue :: Array CloneReq
  , allNames :: Set JsIdent
  }

emptyCloneState :: Set JsIdent -> CloneState
emptyCloneState allNames = { clones: Map.empty, queue: [], allNames }

type Rw a = { val :: a, cloneSt :: CloneState }

mapFold :: forall a b. (CloneState -> a -> Rw b) -> CloneState -> Array a -> Rw (Array b)
mapFold f cst0 = foldl step { val: [], cloneSt: cst0 }
  where
  step acc x =
    let
      r = f acc.cloneSt x
    in
      { val: Array.snoc acc.val r.val, cloneSt: r.cloneSt }

rewriteStmtsWithSet
  :: SafeParamMap
  -> Set JsIdent
  -> CloneState
  -> Array JsStmt
  -> { stmts :: Array JsStmt, cloneSt :: CloneState }
rewriteStmtsWithSet sh ids cst stmts =
  let
    r = mapFold (rewriteStmt sh ids) cst stmts
  in
    { stmts: r.val, cloneSt: r.cloneSt }

rewriteNested :: SafeParamMap -> Set JsIdent -> CloneState -> Array JsStmt -> Rw (Array JsStmt)
rewriteNested sh ids cst stmts =
  let
    active = Set.difference ids (declaredInStmts stmts)
  in
    if Set.isEmpty active then { val: stmts, cloneSt: cst }
    else mapFold (rewriteStmt sh active) cst stmts

rewriteStmt :: SafeParamMap -> Set JsIdent -> CloneState -> JsStmt -> Rw JsStmt
rewriteStmt sh ids cst = case _ of
  JsConst bs ->
    let
      r = mapFold (\c (Tuple id e) -> mapRw (Tuple id) (rewriteExpr sh ids c e)) cst
        (NonEmptyArray.toArray bs)
    in
      { val: maybeJsConst bs r.val, cloneSt: r.cloneSt }
  JsLet bs ->
    let
      r = mapFold (rewriteLetBind sh ids) cst (NonEmptyArray.toArray bs)
    in
      { val: maybeJsLet bs r.val, cloneSt: r.cloneSt }
  JsExprStmt e -> mapRw JsExprStmt (rewriteExpr sh ids cst e)
  JsReturn (Just e) -> mapRw (JsReturn <<< Just) (rewriteExpr sh ids cst e)
  JsIf c t f ->
    let
      rc = rewriteExpr sh ids cst c
      rt = rewriteNested sh ids rc.cloneSt t
      rf = rewriteNested sh ids rt.cloneSt f
    in
      { val: JsIf rc.val rt.val rf.val, cloneSt: rf.cloneSt }
  JsWhile c b ->
    let
      rc = rewriteExpr sh ids cst c
      rb = rewriteNested sh ids rc.cloneSt b
    in
      { val: JsWhile rc.val rb.val, cloneSt: rb.cloneSt }
  JsFor r -> rewriteForStmt sh ids cst r
  JsForIn r ->
    let
      ro = rewriteExpr sh ids cst r.objExpr
      rb = rewriteNested sh (Set.delete r.keyIdent ids) ro.cloneSt r.body
    in
      { val: JsForIn r { objExpr = ro.val, body = rb.val }, cloneSt: rb.cloneSt }
  JsLabeled l b -> mapRw (JsLabeled l) (rewriteNested sh ids cst b)
  other -> { val: other, cloneSt: cst }

rewriteLetBind
  :: SafeParamMap
  -> Set JsIdent
  -> CloneState
  -> Tuple JsIdent (Maybe JsExpr)
  -> Rw (Tuple JsIdent (Maybe JsExpr))
rewriteLetBind sh ids cst (Tuple id mb) = case mb of
  Nothing -> { val: Tuple id Nothing, cloneSt: cst }
  Just e -> mapRw (\e' -> Tuple id (Just e')) (rewriteExpr sh ids cst e)

maybeJsConst
  :: NonEmptyArray.NonEmptyArray (Tuple JsIdent JsExpr) -> Array (Tuple JsIdent JsExpr) -> JsStmt
maybeJsConst orig arr = case NonEmptyArray.fromArray arr of
  Just ne -> JsConst ne
  Nothing -> JsConst orig

maybeJsLet
  :: NonEmptyArray.NonEmptyArray (Tuple JsIdent (Maybe JsExpr))
  -> Array (Tuple JsIdent (Maybe JsExpr))
  -> JsStmt
maybeJsLet orig arr = case NonEmptyArray.fromArray arr of
  Just ne -> JsLet ne
  Nothing -> JsLet orig

rewriteForStmt
  :: SafeParamMap
  -> Set JsIdent
  -> CloneState
  -> { initIdent :: JsIdent
     , initExpr :: JsExpr
     , endIdent :: Maybe (Tuple JsIdent JsExpr)
     , cond :: JsExpr
     , step :: JsExpr
     , body :: Array JsStmt
     }
  -> Rw JsStmt
rewriteForStmt sh ids cst r =
  let
    r1 = rewriteExpr sh ids cst r.initExpr
    r2 = case r.endIdent of
      Nothing -> { val: Nothing, cloneSt: r1.cloneSt }
      Just (Tuple eid e) -> mapRw (Just <<< Tuple eid) (rewriteExpr sh ids r1.cloneSt e)
    innerIds = Set.delete r.initIdent
      ( case r.endIdent of
          Just (Tuple eid _) -> Set.delete eid ids
          Nothing -> ids
      )
    r3 = rewriteExpr sh innerIds r2.cloneSt r.cond
    r4 = rewriteExpr sh innerIds r3.cloneSt r.step
    rb = rewriteNested sh innerIds r4.cloneSt r.body
  in
    { val: JsFor r
        { initExpr = r1.val, endIdent = r2.val, cond = r3.val, step = r4.val, body = rb.val }
    , cloneSt: rb.cloneSt
    }

mapRw :: forall a b. (a -> b) -> Rw a -> Rw b
mapRw f r = { val: f r.val, cloneSt: r.cloneSt }

mapE2
  :: SafeParamMap
  -> Set JsIdent
  -> CloneState
  -> (JsExpr -> JsExpr -> JsExpr)
  -> JsExpr
  -> JsExpr
  -> Rw JsExpr
mapE2 sh ids cst f a b =
  let
    ra = rewriteExpr sh ids cst a
    rb = rewriteExpr sh ids ra.cloneSt b
  in
    { val: f ra.val rb.val, cloneSt: rb.cloneSt }

rewriteExpr :: SafeParamMap -> Set JsIdent -> CloneState -> JsExpr -> Rw JsExpr
rewriteExpr sh ids cst = case _ of
  JsCall (JsProp arrVar@(JsVar (Qualified Nothing id)) "slice") args | Set.member id ids ->
    let
      ra = mapFold (rewriteArrElem sh ids) cst args
      sArgs = case ra.val of
        [] -> [ arrVar, JsUndefined, JsUndefined ]
        [ JsArrayVal s ] -> [ arrVar, s, JsUndefined ]
        [ JsArrayVal s, JsArrayVal e ] -> [ arrVar, s, e ]
        _ -> [ arrVar, JsUndefined, JsUndefined ]
    in
      { val: JsRuntimeCall RN.i32SliceToArrayHelper sArgs, cloneSt: ra.cloneSt }
  JsCall (JsVar (Qualified Nothing callee)) args -> rewriteHelperCall sh ids cst callee args
  JsCall fn args ->
    let
      rf = rewriteExpr sh ids cst fn
      ra = mapFold (rewriteArrElem sh ids) rf.cloneSt args
    in
      { val: JsCall rf.val ra.val, cloneSt: ra.cloneSt }
  JsNew fn args ->
    let
      rf = rewriteExpr sh ids cst fn
      ra = mapFold (rewriteArrElem sh ids) rf.cloneSt args
    in
      { val: JsNew rf.val ra.val, cloneSt: ra.cloneSt }
  JsRuntimeCall h args -> mapRw (JsRuntimeCall h) (mapFold (rewriteExpr sh ids) cst args)
  JsIntrinsic op args -> mapRw (JsIntrinsic op) (mapFold (rewriteExpr sh ids) cst args)
  JsArray es -> mapRw JsArray (mapFold (rewriteArrElem sh ids) cst es)
  JsObject es -> mapRw JsObject (mapFold (rewriteObjElem sh ids) cst es)
  JsProp e p -> mapRw (\x -> JsProp x p) (rewriteExpr sh ids cst e)
  JsIndex a b -> mapE2 sh ids cst JsIndex a b
  JsUnary op e -> mapRw (JsUnary op) (rewriteExpr sh ids cst e)
  JsBinary op a b -> mapE2 sh ids cst (JsBinary op) a b
  JsTernary c t f ->
    let
      rc = rewriteExpr sh ids cst c
      t' = case t of
        JsVar (Qualified Nothing id)
          | Set.member id ids && isSliceCallOf id f ->
              JsRuntimeCall RN.i32SliceToArrayHelper
                [ JsVar (Qualified Nothing id), JsUndefined, JsUndefined ]
        _ -> t
      f' = case f of
        JsVar (Qualified Nothing id)
          | Set.member id ids && isSliceCallOf id t ->
              JsRuntimeCall RN.i32SliceToArrayHelper
                [ JsVar (Qualified Nothing id), JsUndefined, JsUndefined ]
        _ -> f
      rt = rewriteExpr sh ids rc.cloneSt t'
      rf = rewriteExpr sh ids rt.cloneSt f'
    in
      { val: JsTernary rc.val rt.val rf.val, cloneSt: rf.cloneSt }
  JsAssign a b -> mapE2 sh ids cst JsAssign a b
  JsSeq es -> mapRw JsSeq (mapFold (rewriteExpr sh ids) cst es)
  JsPure e -> mapRw JsPure (rewriteExpr sh ids cst e)
  JsComment l e -> mapRw (JsComment l) (rewriteExpr sh ids cst e)
  other -> { val: other, cloneSt: cst }

rewriteHelperCall
  :: SafeParamMap -> Set JsIdent -> CloneState -> JsIdent -> Array JsArrayElem -> Rw JsExpr
rewriteHelperCall sh ids cst callee args =
  let
    ra = mapFold (rewriteArrElem sh ids) cst args
    hitIdxs = collectI32ArgIdxs ids ra.val
  in
    if Set.isEmpty hitIdxs then
      { val: JsCall (JsVar (Qualified Nothing callee)) ra.val, cloneSt: ra.cloneSt }
    else case Map.lookup callee sh of
      Just safeSet | Set.subset hitIdxs safeSet ->
        let
          r = requestClone ra.cloneSt callee hitIdxs
        in
          { val: JsCall (JsVar (Qualified Nothing r.cloneId)) ra.val, cloneSt: r.cloneSt }
      _ ->
        { val: JsCall (JsVar (Qualified Nothing callee)) ra.val, cloneSt: ra.cloneSt }

rewriteArrElem :: SafeParamMap -> Set JsIdent -> CloneState -> JsArrayElem -> Rw JsArrayElem
rewriteArrElem sh ids cst = case _ of
  JsArrayVal e -> mapRw JsArrayVal (rewriteExpr sh ids cst e)
  JsArraySpread e -> mapRw JsArraySpread (rewriteExpr sh ids cst e)

rewriteObjElem :: SafeParamMap -> Set JsIdent -> CloneState -> JsObjElem -> Rw JsObjElem
rewriteObjElem sh ids cst = case _ of
  JsObjProp k e -> mapRw (JsObjProp k) (rewriteExpr sh ids cst e)
  JsObjSpread e -> mapRw JsObjSpread (rewriteExpr sh ids cst e)

collectI32ArgIdxs :: Set JsIdent -> Array JsArrayElem -> Set Int
collectI32ArgIdxs i32Ids =
  _.set <<< foldl
    ( \st el ->
        let
          s' = case el of
            JsArrayVal (JsVar (Qualified Nothing id)) | Set.member id i32Ids ->
              Set.insert st.ix st.set
            _ -> st.set
        in
          { ix: st.ix + 1, set: s' }
    )
    { ix: 0, set: Set.empty }

requestClone :: CloneState -> JsIdent -> Set Int -> { cloneId :: JsIdent, cloneSt :: CloneState }
requestClone cst origId i32Idxs =
  let
    key = identToString origId <> "$i32_" <>
      String.joinWith "_" (map show (Array.fromFoldable i32Idxs))
  in
    case Map.lookup key cst.clones of
      Just existing -> { cloneId: existing, cloneSt: cst }
      Nothing ->
        let
          cloneId = pickFresh cst.allNames key
          cst' =
            { clones: Map.insert key cloneId cst.clones
            , queue: Array.snoc cst.queue { cloneId, origId, i32Idxs }
            , allNames: Set.insert cloneId cst.allNames
            }
        in
          { cloneId, cloneSt: cst' }

materializeClones
  :: Map JsIdent TopArrow -> SafeParamMap -> CloneState -> Map JsIdent (Array JsStmt)
materializeClones topArrows safeHelpers = go Map.empty
  where
  go acc cst = case Array.uncons cst.queue of
    Nothing -> acc
    Just { head: req, tail } ->
      let
        cst1 = cst { queue = tail }
      in
        case Map.lookup req.origId topArrows of
          Nothing -> go acc cst1
          Just arrow ->
            let
              paramSet = Set.fromFoldable $
                Array.mapMaybe (\ix -> Array.index arrow.params ix)
                  (Array.fromFoldable req.i32Idxs)
              r = rewriteStmtsWithSet safeHelpers paramSet cst1 arrow.body
              decl = JsConst
                (NonEmptyArray.singleton (Tuple req.cloneId (JsArrow arrow.params r.stmts)))
              acc' = Map.insertWith append req.origId [ decl ] acc
            in
              go acc' r.cloneSt
