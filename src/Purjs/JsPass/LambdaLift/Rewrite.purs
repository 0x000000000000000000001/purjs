-- | Direct-call verification and call-site rewriting helpers for
-- | `Purjs.JsPass.LambdaLift`.
module Purjs.JsPass.LambdaLift.Rewrite
  ( callsUnderShadow
  , isBranchOnly
  , liftList
  , maybeNe
  , onlyDirectSatCalls
  , renameCollidingFvs
  , rewriteCalls
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NEA
import Data.Foldable (all, any, foldl)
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
  , identToString
  )
import Purjs.JsPass.AstUtil (countLocalRefsStmts, declaredInStmts, substStmts)
import Purjs.JsPass.IifeSimplify.BetaReduce (extractPlainArgs)
import Purjs.JsPass.Scope (allBoundInStmts, pickFresh)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

isBranchOnly :: JsIdent -> Array JsStmt -> Boolean
isBranchOnly target = all case _ of
  JsIf c _ _ -> countLocalRefsStmts target [ JsExprStmt c ] == 0
  s -> countLocalRefsStmts target [ s ] == 0

liftList
  :: forall s a b
   . (s -> a -> { st :: s, val :: b })
  -> s
  -> Array a
  -> { st :: s, out :: Array b }
liftList f st0 = foldl (\a x -> let r = f a.st x in { st: r.st, out: Array.snoc a.out r.val })
  { st: st0, out: [] }

maybeNe :: forall a. NEA.NonEmptyArray a -> Array a -> NEA.NonEmptyArray a
maybeNe orig arr = case NEA.fromArray arr of
  Just ne -> ne
  Nothing -> orig

renameCollidingFvs
  :: Set JsIdent
  -> Array JsIdent
  -> Set JsIdent
  -> Array JsIdent
  -> Array JsStmt
  -> { fvs :: Array JsIdent, body :: Array JsStmt }
renameCollidingFvs usedNames params freeSet freeArr body =
  let
    bodyBound = Set.union (Set.fromFoldable params) (allBoundInStmts body)
    res = foldl
      ( \acc fv ->
          if Set.member fv bodyBound then
            let
              fv' = pickFresh acc.used (identToString fv <> "$c")
            in
              { used: Set.insert fv' acc.used
              , fvs: Array.snoc acc.fvs fv'
              , body: substStmts fv (JsVar (Qualified Nothing fv')) acc.body
              }
          else acc { fvs = Array.snoc acc.fvs fv }
      )
      { used: Set.unions [ usedNames, bodyBound, freeSet ], fvs: [], body }
      freeArr
  in
    { fvs: res.fvs, body: res.body }

-- | Return `true` if any call to `target` in `stmts` occurs in a scope where
-- | any variable in `freeSet` has been shadowed by an inner declaration/param.
callsUnderShadow :: Set JsIdent -> JsIdent -> Array JsStmt -> Boolean
callsUnderShadow freeSet target = goBlock false
  where
  goBlock shadowed ss =
    let
      sh' = shadowed || not (Set.isEmpty (Set.intersection freeSet (declaredInStmts ss)))
    in
      any (goStmt sh') ss

  goStmt sh = case _ of
    JsConst bs -> any (\(Tuple _ e) -> callsUnderShadowExpr freeSet target goBlock sh e) bs
    JsLet bs ->
      any (\(Tuple _ mb) -> maybe false (callsUnderShadowExpr freeSet target goBlock sh) mb) bs
    JsExprStmt e -> callsUnderShadowExpr freeSet target goBlock sh e
    JsReturn (Just e) -> callsUnderShadowExpr freeSet target goBlock sh e
    JsIf c t f -> callsUnderShadowExpr freeSet target goBlock sh c || goBlock sh t || goBlock sh f
    JsWhile c b -> callsUnderShadowExpr freeSet target goBlock sh c || goBlock sh b
    JsFor r ->
      let
        shI = sh || Set.member r.initIdent freeSet || maybe false
          (\(Tuple id _) -> Set.member id freeSet)
          r.endIdent
        goE = callsUnderShadowExpr freeSet target goBlock
      in
        goE sh r.initExpr || maybe false (\(Tuple _ e) -> goE sh e) r.endIdent
          || goE shI r.cond
          || goE shI r.step
          || goBlock shI r.body
    JsForIn r ->
      let
        shI = sh || Set.member r.keyIdent freeSet
      in
        callsUnderShadowExpr freeSet target goBlock sh r.objExpr || goBlock shI r.body
    JsLabeled _ b -> goBlock sh b
    _ -> false

callsUnderShadowExpr
  :: Set JsIdent -> JsIdent -> (Boolean -> Array JsStmt -> Boolean) -> Boolean -> JsExpr -> Boolean
callsUnderShadowExpr freeSet target goBlock = goExpr
  where
  goExpr sh = case _ of
    JsCall (JsVar (Qualified Nothing id)) args | id == target ->
      sh || any (goExpr sh <<< arrE) args
    JsArrow ps b ->
      if Array.elem target ps then false
      else goBlock (sh || foldl (\a p -> a || Set.member p freeSet) false ps) b
    JsRuntimeCall _ args -> any (goExpr sh) args
    JsIntrinsic _ args -> any (goExpr sh) args
    JsArray es -> any (goExpr sh <<< arrE) es
    JsObject es -> any (goExpr sh <<< objE) es
    JsProp e _ -> goExpr sh e
    JsIndex a b -> goExpr sh a || goExpr sh b
    JsCall fn args -> goExpr sh fn || any (goExpr sh <<< arrE) args
    JsNew fn args -> goExpr sh fn || any (goExpr sh <<< arrE) args
    JsUnary _ e -> goExpr sh e
    JsBinary _ a b -> goExpr sh a || goExpr sh b
    JsTernary c t f -> goExpr sh c || goExpr sh t || goExpr sh f
    JsAssign a b -> goExpr sh a || goExpr sh b
    JsSeq es -> any (goExpr sh) es
    JsPure e -> goExpr sh e
    JsComment _ e -> goExpr sh e
    _ -> false

onlyDirectSatCalls :: JsIdent -> Int -> Array JsStmt -> Boolean
onlyDirectSatCalls target arity = all checkStmt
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
    JsFor r -> checkExpr r.initExpr && checkExpr r.cond && checkExpr r.step && all checkStmt r.body
    JsForIn r -> checkExpr r.objExpr && all checkStmt r.body
    JsLabeled _ b -> all checkStmt b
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

rewriteCalls :: JsIdent -> JsIdent -> Array JsExpr -> Array JsStmt -> Array JsStmt
rewriteCalls target liftId fvExprs = map rwStmt
  where
  liftVar = JsVar (Qualified Nothing liftId)
  fvArgs = map JsArrayVal fvExprs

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
    JsCall (JsVar (Qualified Nothing id)) args
      | id == target -> JsCall liftVar (fvArgs <> map rwArr args)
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
