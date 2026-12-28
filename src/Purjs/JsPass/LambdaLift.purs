-- | General non-escaping local closure lambda-lifting to module top-level.
-- | Lifts local `const fn = (p1, ..., pk) => body` bindings (inside loops,
-- | recursive helpers like `Data.Map.Internal.insert`'s `go`, or cold-branch
-- | helpers like `Dhall.Normalize.conv$u`'s `$0`/`$1`) to private top-level
-- | declarations, passing unmutated captured variables as leading parameters.
module Purjs.JsPass.LambdaLift
  ( run
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NEA
import Data.Foldable (all, foldl)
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
  , identToString
  )
import Purjs.JsPass.AstUtil
  ( countLocalRefsStmts
  , declaredInStmts
  , localRefsInExpr
  , localRefsInStmts
  , mutatedVarsInStmts
  )
import Purjs.JsPass.LambdaLift.Rewrite
  ( callsUnderShadow
  , isBranchOnly
  , liftList
  , maybeNe
  , onlyDirectSatCalls
  , renameCollidingFvs
  , rewriteCalls
  )
import Purjs.JsPass.Scope (allBoundInStmts, pickFresh)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type LiftState =
  { topBound :: Set JsIdent
  , usedNames :: Set JsIdent
  , lifted :: Array JsStmt
  }

run :: Array JsStmt -> Array JsStmt
run stmts =
  let
    topBound = declaredInStmts stmts
    used0 = Set.unions [ topBound, allBoundInStmts stmts, localRefsInStmts stmts ]
    res = foldl stepTop { st: { topBound, usedNames: used0, lifted: [] }, out: [] } stmts
  in
    res.out
  where
  stepTop acc topStmt =
    let
      mutated = mutatedVarsInStmts [ topStmt ]
      beforeCount = Array.length acc.st.lifted
      r = liftInTopStmt mutated acc.st topStmt
      newLifted = Array.drop beforeCount r.st.lifted
    in
      { st: r.st, out: acc.out <> newLifted <> [ r.stmt ] }

liftInTopStmt :: Set JsIdent -> LiftState -> JsStmt -> { st :: LiftState, stmt :: JsStmt }
liftInTopStmt mutated st0 = case _ of
  JsConst bs ->
    let
      res = liftList
        ( \st (Tuple id e) ->
            let x = liftInExpr mutated Set.empty false st e in { st: x.st, val: Tuple id x.expr }
        )
        st0
        (NEA.toArray bs)
    in
      { st: res.st, stmt: JsConst (maybeNe bs res.out) }
  other -> { st: st0, stmt: other }

liftInBlock
  :: Set JsIdent
  -> Set JsIdent
  -> Boolean
  -> LiftState
  -> Array JsStmt
  -> { st :: LiftState, stmts :: Array JsStmt }
liftInBlock mutated outerScope inLoop st0 stmts0 =
  let
    blkScope = Set.union outerScope (declaredInStmts stmts0)
    desc = foldl
      ( \a s ->
          let
            r = liftInStmt mutated blkScope inLoop a.st s
          in
            { st: r.st, out: Array.snoc a.out r.stmt }
      )
      { st: st0, out: [] }
      stmts0
  in
    liftBlockPass mutated blkScope inLoop desc.st desc.out

liftBlockPass
  :: Set JsIdent
  -> Set JsIdent
  -> Boolean
  -> LiftState
  -> Array JsStmt
  -> { st :: LiftState, stmts :: Array JsStmt }
liftBlockPass mutated blkScope inLoop st0 stmts = go 0 st0 []
  where
  len = Array.length stmts

  go ix st acc
    | ix >= len = { st, stmts: acc }
    | otherwise = case Array.index stmts ix of
        Nothing -> { st, stmts: acc }
        Just stmt@(JsConst bs)
          | [ Tuple fnId (JsArrow params body) ] <- NEA.toArray bs
          , rest <- Array.drop (ix + 1) stmts
          , Just liftedRes <- tryLiftLocal mutated blkScope inLoop st acc fnId params body rest ->
              let
                next = liftBlockPass mutated blkScope inLoop liftedRes.st liftedRes.rest
              in
                { st: next.st, stmts: acc <> next.stmts }
          | otherwise -> go (ix + 1) st (Array.snoc acc stmt)
        Just stmt -> go (ix + 1) st (Array.snoc acc stmt)

tryLiftLocal
  :: Set JsIdent
  -> Set JsIdent
  -> Boolean
  -> LiftState
  -> Array JsStmt
  -> JsIdent
  -> Array JsIdent
  -> Array JsStmt
  -> Array JsStmt
  -> Maybe { st :: LiftState, rest :: Array JsStmt }
tryLiftLocal mutated blkScope inLoop st prefix fnId params body rest =
  let
    selfCalls = countLocalRefsStmts fnId body
    restCalls = countLocalRefsStmts fnId rest
    worthLifting = inLoop || selfCalls > 0 || restCalls >= 2 || isBranchOnly fnId rest
    arity = Array.length params
    bodyRefs = localRefsInExpr (JsArrow params body)
    freeSet = Set.intersection bodyRefs (Set.delete fnId blkScope)
    freeArr = Array.fromFoldable freeSet
    nFree = Array.length freeArr
  in
    if
      not worthLifting || restCalls == 0 || nFree > 6 || nFree + arity > 10
        || countLocalRefsStmts fnId prefix > 0
        || not (all (\v -> not (Set.member v mutated)) freeArr)
        || callsUnderShadow freeSet fnId body
        || callsUnderShadow freeSet fnId rest
        || not (onlyDirectSatCalls fnId arity body)
        || not (onlyDirectSatCalls fnId arity rest) then
      Nothing
    else
      let
        liftId = pickFresh st.usedNames (identToString fnId <> "$l")
        fvExprs = map (JsVar <<< Qualified Nothing) freeArr
        renRes = renameCollidingFvs st.usedNames params freeSet freeArr body
        body' = rewriteCalls fnId liftId (map (JsVar <<< Qualified Nothing) renRes.fvs) renRes.body
        rest' = rewriteCalls fnId liftId fvExprs rest
        liftStmt = JsConst (NEA.singleton (Tuple liftId (JsArrow (renRes.fvs <> params) body')))
        st' =
          { topBound: Set.insert liftId st.topBound
          , usedNames: Set.insert liftId st.usedNames
          , lifted: Array.snoc st.lifted liftStmt
          }
      in
        Just { st: st', rest: rest' }

liftInStmt
  :: Set JsIdent
  -> Set JsIdent
  -> Boolean
  -> LiftState
  -> JsStmt
  -> { st :: LiftState, stmt :: JsStmt }
liftInStmt mutated sc inLoop st0 = case _ of
  JsConst bs ->
    let
      r = liftList
        ( \st (Tuple id e) ->
            let x = liftInExpr mutated sc inLoop st e in { st: x.st, val: Tuple id x.expr }
        )
        st0
        (NEA.toArray bs)
    in
      { st: r.st, stmt: JsConst (maybeNe bs r.out) }
  JsLet bs ->
    let
      r = liftList
        ( \st (Tuple id mb) -> case mb of
            Nothing -> { st, val: Tuple id Nothing }
            Just e ->
              let x = liftInExpr mutated sc inLoop st e in { st: x.st, val: Tuple id (Just x.expr) }
        )
        st0
        (NEA.toArray bs)
    in
      { st: r.st, stmt: JsLet (maybeNe bs r.out) }
  JsExprStmt e ->
    let x = liftInExpr mutated sc inLoop st0 e in { st: x.st, stmt: JsExprStmt x.expr }
  JsReturn (Just e) ->
    let x = liftInExpr mutated sc inLoop st0 e in { st: x.st, stmt: JsReturn (Just x.expr) }
  JsIf c t f ->
    let
      xc = liftInExpr mutated sc inLoop st0 c
      xt = liftInBlock mutated sc inLoop xc.st t
      xf = liftInBlock mutated sc inLoop xt.st f
    in
      { st: xf.st, stmt: JsIf xc.expr xt.stmts xf.stmts }
  JsWhile c b ->
    let
      xc = liftInExpr mutated sc true st0 c
      xb = liftInBlock mutated sc true xc.st b
    in
      { st: xb.st, stmt: JsWhile xc.expr xb.stmts }
  JsFor r -> liftForStmt mutated sc inLoop st0 r
  JsForIn r ->
    let
      xo = liftInExpr mutated sc inLoop st0 r.objExpr
      xb = liftInBlock mutated (Set.insert r.keyIdent sc) true xo.st r.body
    in
      { st: xb.st, stmt: JsForIn r { objExpr = xo.expr, body = xb.stmts } }
  JsLabeled l b ->
    let
      xb = liftInBlock mutated sc inLoop st0 b
    in
      { st: xb.st, stmt: JsLabeled l xb.stmts }
  other -> { st: st0, stmt: other }

liftForStmt
  :: Set JsIdent
  -> Set JsIdent
  -> Boolean
  -> LiftState
  -> { initIdent :: JsIdent
     , initExpr :: JsExpr
     , endIdent :: Maybe (Tuple JsIdent JsExpr)
     , cond :: JsExpr
     , step :: JsExpr
     , body :: Array JsStmt
     }
  -> { st :: LiftState, stmt :: JsStmt }
liftForStmt mutated sc inLoop st0 r =
  let
    forSc = Set.insert r.initIdent case r.endIdent of
      Just (Tuple eid _) -> Set.insert eid sc
      Nothing -> sc
    xi = liftInExpr mutated sc inLoop st0 r.initExpr
    xe = case r.endIdent of
      Nothing -> { st: xi.st, endId: Nothing }
      Just (Tuple eid ee) ->
        let
          x = liftInExpr mutated sc inLoop xi.st ee
        in
          { st: x.st, endId: Just (Tuple eid x.expr) }
    xc = liftInExpr mutated forSc true xe.st r.cond
    xs = liftInExpr mutated forSc true xc.st r.step
    xb = liftInBlock mutated forSc true xs.st r.body
  in
    { st: xb.st
    , stmt: JsFor r
        { initExpr = xi.expr, endIdent = xe.endId, cond = xc.expr, step = xs.expr, body = xb.stmts }
    }

liftInExpr
  :: Set JsIdent
  -> Set JsIdent
  -> Boolean
  -> LiftState
  -> JsExpr
  -> { st :: LiftState, expr :: JsExpr }
liftInExpr mutated sc inLoop st0 = case _ of
  JsArrow ps b ->
    let
      xb = liftInBlock mutated (Set.union sc (Set.fromFoldable ps)) inLoop st0 b
    in
      { st: xb.st, expr: JsArrow ps xb.stmts }
  JsCall fn args -> liftCallLike mutated sc inLoop st0 JsCall fn args
  JsNew fn args -> liftCallLike mutated sc inLoop st0 JsNew fn args
  JsRuntimeCall h args ->
    let r = liftExprList mutated sc inLoop st0 args in { st: r.st, expr: JsRuntimeCall h r.out }
  JsIntrinsic op args ->
    let r = liftExprList mutated sc inLoop st0 args in { st: r.st, expr: JsIntrinsic op r.out }
  JsArray es ->
    let xa = liftArrElems mutated sc inLoop st0 es in { st: xa.st, expr: JsArray xa.elems }
  JsObject es -> liftObjElems mutated sc inLoop st0 es
  JsProp e p -> let x = liftInExpr mutated sc inLoop st0 e in { st: x.st, expr: JsProp x.expr p }
  JsIndex a b -> liftPair mutated sc inLoop st0 JsIndex a b
  JsUnary op e ->
    let x = liftInExpr mutated sc inLoop st0 e in { st: x.st, expr: JsUnary op x.expr }
  JsBinary op a b -> liftPair mutated sc inLoop st0 (JsBinary op) a b
  JsTernary c t f ->
    let
      xc = liftInExpr mutated sc inLoop st0 c
      xt = liftInExpr mutated sc inLoop xc.st t
      xf = liftInExpr mutated sc inLoop xt.st f
    in
      { st: xf.st, expr: JsTernary xc.expr xt.expr xf.expr }
  JsAssign a b -> liftPair mutated sc inLoop st0 JsAssign a b
  JsSeq es -> let r = liftExprList mutated sc inLoop st0 es in { st: r.st, expr: JsSeq r.out }
  JsPure e -> let x = liftInExpr mutated sc inLoop st0 e in { st: x.st, expr: JsPure x.expr }
  JsComment l e ->
    let x = liftInExpr mutated sc inLoop st0 e in { st: x.st, expr: JsComment l x.expr }
  other -> { st: st0, expr: other }

liftPair
  :: Set JsIdent
  -> Set JsIdent
  -> Boolean
  -> LiftState
  -> (JsExpr -> JsExpr -> JsExpr)
  -> JsExpr
  -> JsExpr
  -> { st :: LiftState, expr :: JsExpr }
liftPair mutated sc inLoop st0 mk a b =
  let
    xa = liftInExpr mutated sc inLoop st0 a
    xb = liftInExpr mutated sc inLoop xa.st b
  in
    { st: xb.st, expr: mk xa.expr xb.expr }

liftCallLike
  :: Set JsIdent
  -> Set JsIdent
  -> Boolean
  -> LiftState
  -> (JsExpr -> Array JsArrayElem -> JsExpr)
  -> JsExpr
  -> Array JsArrayElem
  -> { st :: LiftState, expr :: JsExpr }
liftCallLike mutated sc inLoop st0 mk fn args =
  let
    xf = liftInExpr mutated sc inLoop st0 fn
    xa = liftArrElems mutated sc inLoop xf.st args
  in
    { st: xa.st, expr: mk xf.expr xa.elems }

liftExprList
  :: Set JsIdent
  -> Set JsIdent
  -> Boolean
  -> LiftState
  -> Array JsExpr
  -> { st :: LiftState, out :: Array JsExpr }
liftExprList m sc lp = liftList \st e ->
  let x = liftInExpr m sc lp st e in { st: x.st, val: x.expr }

liftArrElems
  :: Set JsIdent
  -> Set JsIdent
  -> Boolean
  -> LiftState
  -> Array JsArrayElem
  -> { st :: LiftState, elems :: Array JsArrayElem }
liftArrElems m sc lp st0 es =
  let
    r = liftList
      ( \st el -> case el of
          JsArrayVal e -> let x = liftInExpr m sc lp st e in { st: x.st, val: JsArrayVal x.expr }
          JsArraySpread e ->
            let x = liftInExpr m sc lp st e in { st: x.st, val: JsArraySpread x.expr }
      )
      st0
      es
  in
    { st: r.st, elems: r.out }

liftObjElems
  :: Set JsIdent
  -> Set JsIdent
  -> Boolean
  -> LiftState
  -> Array JsObjElem
  -> { st :: LiftState, expr :: JsExpr }
liftObjElems m sc lp st0 es =
  let
    r = liftList
      ( \st el -> case el of
          JsObjProp k e -> let x = liftInExpr m sc lp st e in { st: x.st, val: JsObjProp k x.expr }
          JsObjSpread e -> let x = liftInExpr m sc lp st e in { st: x.st, val: JsObjSpread x.expr }
      )
      st0
      es
  in
    { st: r.st, expr: JsObject r.out }
