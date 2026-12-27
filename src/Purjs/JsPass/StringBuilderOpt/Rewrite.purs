-- | Statement/expression rewriter and monomorphic `$sb` helper cloner for
-- | `Purjs.JsPass.StringBuilderOpt`.
module Purjs.JsPass.StringBuilderOpt.Rewrite
  ( BuilderMode(..)
  , CloneReq
  , CloneState
  , emptyCloneState
  , rewriteStmtsWithMap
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
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  , identToString
  )
import Purjs.JsPass.AstUtil (declaredInStmts)
import Purjs.JsPass.Scope (pickFresh)
import Purjs.JsPass.StringBuilderOpt.Analyze (PushParamMap, TopArrow)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

data BuilderMode
  = ModeScalar -- `let out = ""; out = out + s; ... out`
  | ModeBoxed -- `const out = { v: "" }; out.v = out.v + s; ... out.v`

derive instance Eq BuilderMode

type BuilderMap = Map JsIdent BuilderMode

type CloneReq = { cloneId :: JsIdent, origId :: JsIdent, sbIdxs :: Set Int }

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

mapRw :: forall a b. (a -> b) -> Rw a -> Rw b
mapRw f r = { val: f r.val, cloneSt: r.cloneSt }

mapE2
  :: PushParamMap
  -> BuilderMap
  -> CloneState
  -> (JsExpr -> JsExpr -> JsExpr)
  -> JsExpr
  -> JsExpr
  -> Rw JsExpr
mapE2 ph bmap cst f a b =
  let
    ra = rewriteExpr ph bmap cst a
    rb = rewriteExpr ph bmap ra.cloneSt b
  in
    { val: f ra.val rb.val, cloneSt: rb.cloneSt }

builderRefExpr :: JsIdent -> BuilderMode -> JsExpr
builderRefExpr id = case _ of
  ModeScalar -> JsVar (Qualified Nothing id)
  ModeBoxed -> JsProp (JsVar (Qualified Nothing id)) "v"

rewriteStmtsWithMap
  :: PushParamMap
  -> BuilderMap
  -> CloneState
  -> Array JsStmt
  -> { stmts :: Array JsStmt, cloneSt :: CloneState }
rewriteStmtsWithMap ph bmap cst stmts =
  let
    r = mapFold (rewriteStmt ph bmap) cst stmts
  in
    { stmts: r.val, cloneSt: r.cloneSt }

rewriteNested :: PushParamMap -> BuilderMap -> CloneState -> Array JsStmt -> Rw (Array JsStmt)
rewriteNested ph bmap cst stmts =
  let
    active = foldl (flip Map.delete) bmap (declaredInStmts stmts)
  in
    if Map.isEmpty active then { val: stmts, cloneSt: cst }
    else mapFold (rewriteStmt ph active) cst stmts

rewriteStmt :: PushParamMap -> BuilderMap -> CloneState -> JsStmt -> Rw JsStmt
rewriteStmt ph bmap cst = case _ of
  JsExprStmt (JsCall (JsProp (JsVar (Qualified Nothing id)) "push") args)
    | Just mode <- Map.lookup id bmap ->
        let
          ra = mapFold (rewriteArrElem ph bmap) cst args
          lhs = builderRefExpr id mode
          rhs = foldl (\acc el -> JsBinary JsAdd acc (arrElemE el)) lhs ra.val
        in
          { val: JsExprStmt (JsAssign lhs rhs), cloneSt: ra.cloneSt }
  JsConst bs ->
    let
      r = mapFold (\c (Tuple id e) -> mapRw (Tuple id) (rewriteExpr ph bmap c e)) cst
        (NonEmptyArray.toArray bs)
    in
      { val: maybeJsConst bs r.val, cloneSt: r.cloneSt }
  JsLet bs ->
    let
      r = mapFold (rewriteLetBind ph bmap) cst (NonEmptyArray.toArray bs)
    in
      { val: maybeJsLet bs r.val, cloneSt: r.cloneSt }
  JsExprStmt e -> mapRw JsExprStmt (rewriteExpr ph bmap cst e)
  JsReturn (Just e) -> mapRw (JsReturn <<< Just) (rewriteExpr ph bmap cst e)
  JsIf c t f ->
    let
      rc = rewriteExpr ph bmap cst c
      rt = rewriteNested ph bmap rc.cloneSt t
      rf = rewriteNested ph bmap rt.cloneSt f
    in
      { val: JsIf rc.val rt.val rf.val, cloneSt: rf.cloneSt }
  JsWhile c b ->
    let
      rc = rewriteExpr ph bmap cst c
      rb = rewriteNested ph bmap rc.cloneSt b
    in
      { val: JsWhile rc.val rb.val, cloneSt: rb.cloneSt }
  JsFor r -> rewriteForStmt ph bmap cst r
  JsForIn r ->
    let
      ro = rewriteExpr ph bmap cst r.objExpr
      rb = rewriteNested ph (Map.delete r.keyIdent bmap) ro.cloneSt r.body
    in
      { val: JsForIn r { objExpr = ro.val, body = rb.val }, cloneSt: rb.cloneSt }
  JsLabeled l b -> mapRw (JsLabeled l) (rewriteNested ph bmap cst b)
  other -> { val: other, cloneSt: cst }

rewriteLetBind
  :: PushParamMap
  -> BuilderMap
  -> CloneState
  -> Tuple JsIdent (Maybe JsExpr)
  -> Rw (Tuple JsIdent (Maybe JsExpr))
rewriteLetBind ph bmap cst (Tuple id mb) = case mb of
  Nothing -> { val: Tuple id Nothing, cloneSt: cst }
  Just e -> mapRw (\e' -> Tuple id (Just e')) (rewriteExpr ph bmap cst e)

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
  :: PushParamMap
  -> BuilderMap
  -> CloneState
  -> { initIdent :: JsIdent
     , initExpr :: JsExpr
     , endIdent :: Maybe (Tuple JsIdent JsExpr)
     , cond :: JsExpr
     , step :: JsExpr
     , body :: Array JsStmt
     }
  -> Rw JsStmt
rewriteForStmt ph bmap cst r =
  let
    r1 = rewriteExpr ph bmap cst r.initExpr
    r2 = case r.endIdent of
      Nothing -> { val: Nothing, cloneSt: r1.cloneSt }
      Just (Tuple eid e) -> mapRw (Just <<< Tuple eid) (rewriteExpr ph bmap r1.cloneSt e)
    innerMap = Map.delete r.initIdent
      ( case r.endIdent of
          Just (Tuple eid _) -> Map.delete eid bmap
          Nothing -> bmap
      )
    r3 = rewriteExpr ph innerMap r2.cloneSt r.cond
    r4 = rewriteExpr ph innerMap r3.cloneSt r.step
    rb = rewriteNested ph innerMap r4.cloneSt r.body
  in
    { val: JsFor r
        { initExpr = r1.val, endIdent = r2.val, cond = r3.val, step = r4.val, body = rb.val }
    , cloneSt: rb.cloneSt
    }

rewriteExpr :: PushParamMap -> BuilderMap -> CloneState -> JsExpr -> Rw JsExpr
rewriteExpr ph bmap cst = case _ of
  JsCall (JsProp (JsVar (Qualified Nothing id)) "join") [ JsArrayVal (JsString "") ]
    | Just mode <- Map.lookup id bmap ->
        { val: builderRefExpr id mode, cloneSt: cst }
  JsCall (JsVar (Qualified Nothing callee)) args -> rewriteHelperCall ph bmap cst callee args
  JsCall fn args ->
    let
      rf = rewriteExpr ph bmap cst fn
      ra = mapFold (rewriteArrElem ph bmap) rf.cloneSt args
    in
      { val: JsCall rf.val ra.val, cloneSt: ra.cloneSt }
  JsNew fn args ->
    let
      rf = rewriteExpr ph bmap cst fn
      ra = mapFold (rewriteArrElem ph bmap) rf.cloneSt args
    in
      { val: JsNew rf.val ra.val, cloneSt: ra.cloneSt }
  JsRuntimeCall h args -> mapRw (JsRuntimeCall h) (mapFold (rewriteExpr ph bmap) cst args)
  JsIntrinsic op args -> mapRw (JsIntrinsic op) (mapFold (rewriteExpr ph bmap) cst args)
  JsArray es -> mapRw JsArray (mapFold (rewriteArrElem ph bmap) cst es)
  JsObject es -> mapRw JsObject (mapFold (rewriteObjElem ph bmap) cst es)
  JsProp e p -> mapRw (\x -> JsProp x p) (rewriteExpr ph bmap cst e)
  JsIndex a b -> mapE2 ph bmap cst JsIndex a b
  JsUnary op e -> mapRw (JsUnary op) (rewriteExpr ph bmap cst e)
  JsBinary op a b -> mapE2 ph bmap cst (JsBinary op) a b
  JsTernary c t f ->
    let
      rc = rewriteExpr ph bmap cst c
      rt = rewriteExpr ph bmap rc.cloneSt t
      rf = rewriteExpr ph bmap rt.cloneSt f
    in
      { val: JsTernary rc.val rt.val rf.val, cloneSt: rf.cloneSt }
  JsAssign a b -> mapE2 ph bmap cst JsAssign a b
  JsSeq es -> mapRw JsSeq (mapFold (rewriteExpr ph bmap) cst es)
  JsPure e -> mapRw JsPure (rewriteExpr ph bmap cst e)
  JsComment l e -> mapRw (JsComment l) (rewriteExpr ph bmap cst e)
  other -> { val: other, cloneSt: cst }

rewriteHelperCall
  :: PushParamMap -> BuilderMap -> CloneState -> JsIdent -> Array JsArrayElem -> Rw JsExpr
rewriteHelperCall ph bmap cst callee args =
  let
    ra = mapFold (rewriteArrElem ph bmap) cst args
    hitIdxs = collectBoxedArgIdxs bmap ra.val
  in
    if Set.isEmpty hitIdxs then
      { val: JsCall (JsVar (Qualified Nothing callee)) ra.val, cloneSt: ra.cloneSt }
    else case Map.lookup callee ph of
      Just safeSet | Set.subset hitIdxs safeSet ->
        let
          r = requestClone ra.cloneSt callee hitIdxs
        in
          { val: JsCall (JsVar (Qualified Nothing r.cloneId)) ra.val, cloneSt: r.cloneSt }
      _ ->
        { val: JsCall (JsVar (Qualified Nothing callee)) ra.val, cloneSt: ra.cloneSt }

rewriteArrElem :: PushParamMap -> BuilderMap -> CloneState -> JsArrayElem -> Rw JsArrayElem
rewriteArrElem ph bmap cst = case _ of
  JsArrayVal e -> mapRw JsArrayVal (rewriteExpr ph bmap cst e)
  JsArraySpread e -> mapRw JsArraySpread (rewriteExpr ph bmap cst e)

rewriteObjElem :: PushParamMap -> BuilderMap -> CloneState -> JsObjElem -> Rw JsObjElem
rewriteObjElem ph bmap cst = case _ of
  JsObjProp k e -> mapRw (JsObjProp k) (rewriteExpr ph bmap cst e)
  JsObjSpread e -> mapRw JsObjSpread (rewriteExpr ph bmap cst e)

arrElemE :: JsArrayElem -> JsExpr
arrElemE = case _ of
  JsArrayVal e -> e
  JsArraySpread e -> e

collectBoxedArgIdxs :: BuilderMap -> Array JsArrayElem -> Set Int
collectBoxedArgIdxs bmap =
  _.set <<< foldl
    ( \st el ->
        let
          s' = case el of
            JsArrayVal (JsVar (Qualified Nothing id))
              | Map.lookup id bmap == Just ModeBoxed -> Set.insert st.ix st.set
            _ -> st.set
        in
          { ix: st.ix + 1, set: s' }
    )
    { ix: 0, set: Set.empty }

requestClone :: CloneState -> JsIdent -> Set Int -> { cloneId :: JsIdent, cloneSt :: CloneState }
requestClone cst origId sbIdxs =
  let
    key = identToString origId <> "$sb_" <>
      String.joinWith "_" (map show (Array.fromFoldable sbIdxs))
  in
    case Map.lookup key cst.clones of
      Just existing -> { cloneId: existing, cloneSt: cst }
      Nothing ->
        let
          cloneId = pickFresh cst.allNames key
          cst' =
            { clones: Map.insert key cloneId cst.clones
            , queue: Array.snoc cst.queue { cloneId, origId, sbIdxs }
            , allNames: Set.insert cloneId cst.allNames
            }
        in
          { cloneId, cloneSt: cst' }

materializeClones
  :: Map JsIdent TopArrow -> PushParamMap -> CloneState -> Map JsIdent (Array JsStmt)
materializeClones topArrows pushHelpers = go Map.empty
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
              paramMap = Map.fromFoldable $
                Array.mapMaybe (\ix -> map (\p -> Tuple p ModeBoxed) (Array.index arrow.params ix))
                  (Array.fromFoldable req.sbIdxs)
              r = rewriteStmtsWithMap pushHelpers paramMap cst1 arrow.body
              decl = JsConst
                (NonEmptyArray.singleton (Tuple req.cloneId (JsArrow arrow.params r.stmts)))
              acc' = Map.insertWith append req.origId [ decl ] acc
            in
              go acc' r.cloneSt
