-- | Unconditional expression-position IIFE hoisting for
-- | `Purjs.JsPass.IifeSimplify`.
module Purjs.JsPass.IifeSimplify.Hoist
  ( tryHoistExprIife
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  )
import Purjs.JsPass.AstUtil
  ( hasReturnInStmts
  , isImmutablePureExpr
  , localRefsInStmt
  )
import Purjs.JsPass.IifeSimplify.MultiReturn (rewriteReturnsToAssign)
import Purjs.JsPass.Scope
  ( allBoundInStmts
  , pickFresh
  , renameCollidingDecls
  , renameCollidingInitAndExpr
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type HoistOut =
  { prefix :: Array JsStmt
  , stmt :: JsStmt
  }

-- | Hoist the first unconditionally-evaluated zero-arg IIFE `(() => { body })()`
-- | out of `stmt` when all expressions evaluated before it are immutable pure
-- | (or a `const` object method receiver like `out.push(...)` whose method is
-- | not mutated by `body`).
tryHoistExprIife
  :: Boolean
  -> Set JsIdent
  -> Set JsIdent
  -> Set JsIdent
  -> JsStmt
  -> Maybe HoistOut
tryHoistExprIife allowMulti mutated forbidden used stmt = do
  found <- findFirstIifeInStmt mutated stmt
  let
    extraRefs = localRefsInStmt (found.rebuild JsUndefined)
    allForb = Set.union forbidden extraRefs
    allUsed = Set.unions [ used, extraRefs, allBoundInStmts found.body ]
  case Array.unsnoc found.body of
    Just { init, last: JsReturn (Just retExpr) }
      | not (hasReturnInStmts init)
      , not (found.needsMethodSafe && mutatesProp found.body) ->
          let
            res = renameCollidingInitAndExpr allForb allUsed init retExpr
          in
            Just { prefix: res.init, stmt: found.rebuild res.expr }
    _
      | allowMulti
      , not (found.needsMethodSafe && mutatesProp found.body) -> do
          let tmpId = pickFresh (Set.union allForb allUsed) "$iife"
          rewritten <- rewriteReturnsToAssign (JsVar (Qualified Nothing tmpId)) found.body
          let
            renamed = renameCollidingDecls (Set.insert tmpId allForb) (Set.insert tmpId allUsed)
              rewritten
            letStmt = JsLet (NonEmptyArray.singleton (Tuple tmpId Nothing))
          Just
            { prefix: Array.cons letStmt renamed
            , stmt: found.rebuild (JsVar (Qualified Nothing tmpId))
            }
      | otherwise -> Nothing

mutatesProp :: Array JsStmt -> Boolean
mutatesProp = Array.any checkStmt
  where
  checkStmt = case _ of
    JsConst bs -> Array.any (\(Tuple _ e) -> checkExpr e) (NonEmptyArray.toArray bs)
    JsLet bs -> Array.any
      ( \(Tuple _ mb) -> case mb of
          Just e -> checkExpr e
          Nothing -> false
      )
      (NonEmptyArray.toArray bs)
    JsExprStmt e -> checkExpr e
    JsReturn (Just e) -> checkExpr e
    JsIf c t f -> checkExpr c || mutatesProp t || mutatesProp f
    JsWhile c b -> checkExpr c || mutatesProp b
    JsFor r -> checkExpr r.initExpr || checkExpr r.cond || checkExpr r.step || mutatesProp r.body
    JsForIn r -> checkExpr r.objExpr || mutatesProp r.body
    JsLabeled _ b -> mutatesProp b
    _ -> false

  checkExpr = case _ of
    JsAssign (JsProp _ _) _ -> true
    JsAssign a b -> checkExpr a || checkExpr b
    JsUnary _ e -> checkExpr e
    JsBinary _ a b -> checkExpr a || checkExpr b
    JsTernary c t f -> checkExpr c || checkExpr t || checkExpr f
    JsCall fn args -> checkExpr fn || Array.any (checkExpr <<< arrElemE) args
    JsNew fn args -> checkExpr fn || Array.any (checkExpr <<< arrElemE) args
    JsRuntimeCall _ args -> Array.any checkExpr args
    JsIntrinsic _ args -> Array.any checkExpr args
    JsArray es -> Array.any (checkExpr <<< arrElemE) es
    JsObject es -> Array.any (checkExpr <<< objElemE) es
    JsProp e _ -> checkExpr e
    JsIndex a b -> checkExpr a || checkExpr b
    JsSeq es -> Array.any checkExpr es
    JsPure e -> checkExpr e
    JsComment _ e -> checkExpr e
    _ -> false

type FoundIife =
  { body :: Array JsStmt
  , needsMethodSafe :: Boolean
  , rebuild :: JsExpr -> JsStmt
  }

type FoundExprIife =
  { body :: Array JsStmt
  , needsMethodSafe :: Boolean
  , rebuild :: JsExpr -> JsExpr
  }

findFirstIifeInStmt :: Set JsIdent -> JsStmt -> Maybe FoundIife
findFirstIifeInStmt mutated = case _ of
  JsConst bs | [ Tuple id rhs ] <- NonEmptyArray.toArray bs ->
    map (\f -> f { rebuild = \e -> JsConst (NonEmptyArray.singleton (Tuple id (f.rebuild e))) })
      (findFirstIife mutated rhs)
  JsReturn (Just rhs) ->
    map (\f -> f { rebuild = \e -> JsReturn (Just (f.rebuild e)) }) (findFirstIife mutated rhs)
  JsExprStmt rhs ->
    map (\f -> f { rebuild = \e -> JsExprStmt (f.rebuild e) }) (findFirstIife mutated rhs)
  JsIf cond t f ->
    map (\r -> r { rebuild = \e -> JsIf (r.rebuild e) t f }) (findFirstIife mutated cond)
  _ -> Nothing

findFirstIife :: Set JsIdent -> JsExpr -> Maybe FoundExprIife
findFirstIife mutated = case _ of
  JsCall (JsArrow [] body) [] ->
    Just { body, needsMethodSafe: false, rebuild: identity }
  JsUnary op e ->
    map (\f -> f { rebuild = JsUnary op <<< f.rebuild }) (findFirstIife mutated e)
  JsBinary op a b -> case findFirstIife mutated a of
    Just f -> Just (f { rebuild = \e -> JsBinary op (f.rebuild e) b })
    Nothing
      | op /= JsAnd && op /= JsOr && isImmutablePureExpr mutated a ->
          map (\f -> f { rebuild = \e -> JsBinary op a (f.rebuild e) }) (findFirstIife mutated b)
      | otherwise -> Nothing
  JsTernary c t f ->
    map (\r -> r { rebuild = \e -> JsTernary (r.rebuild e) t f }) (findFirstIife mutated c)
  JsProp e p ->
    map (\f -> f { rebuild = \x -> JsProp (f.rebuild x) p }) (findFirstIife mutated e)
  JsIndex a b -> case findFirstIife mutated a of
    Just f -> Just (f { rebuild = \e -> JsIndex (f.rebuild e) b })
    Nothing
      | isImmutablePureExpr mutated a ->
          map (\f -> f { rebuild = \e -> JsIndex a (f.rebuild e) }) (findFirstIife mutated b)
      | otherwise -> Nothing
  JsAssign lhs rhs -> case lhs of
    JsVar _ ->
      map (\f -> f { rebuild = JsAssign lhs <<< f.rebuild }) (findFirstIife mutated rhs)
    JsIndex arr idx | isImmutablePureExpr mutated arr && isImmutablePureExpr mutated idx ->
      map (\f -> f { rebuild = JsAssign lhs <<< f.rebuild }) (findFirstIife mutated rhs)
    JsProp obj _ | isImmutablePureExpr mutated obj ->
      map (\f -> f { rebuild = JsAssign lhs <<< f.rebuild }) (findFirstIife mutated rhs)
    _ -> Nothing
  JsCall fn args -> case findFirstIife mutated fn of
    Just f -> Just (f { rebuild = \e -> JsCall (f.rebuild e) args })
    Nothing
      | isImmutablePureExpr mutated fn ->
          map (\f -> f { rebuild = JsCall fn <<< f.rebuild }) (findInArrayElems mutated false args)
      | isConstMethodRecv mutated fn ->
          map (\f -> f { rebuild = JsCall fn <<< f.rebuild }) (findInArrayElems mutated true args)
      | otherwise -> Nothing
  JsRuntimeCall h args ->
    map (\f -> f { rebuild = JsRuntimeCall h <<< f.rebuild }) (findInExprList mutated args)
  JsIntrinsic op args ->
    map (\f -> f { rebuild = JsIntrinsic op <<< f.rebuild }) (findInExprList mutated args)
  JsArray elems ->
    map (\f -> f { rebuild = JsArray <<< f.rebuild }) (findInArrayElems mutated false elems)
  JsObject elems ->
    map (\f -> f { rebuild = JsObject <<< f.rebuild }) (findInObjElems mutated elems)
  JsComment l e ->
    map (\f -> f { rebuild = JsComment l <<< f.rebuild }) (findFirstIife mutated e)
  _ -> Nothing

isConstMethodRecv :: Set JsIdent -> JsExpr -> Boolean
isConstMethodRecv mutated = case _ of
  JsProp (JsVar (Qualified Nothing id)) _ -> not (Set.member id mutated)
  JsProp (JsVar (Qualified (Just _) _)) _ -> true
  JsProp (JsGlobal _) _ -> true
  _ -> false

findInArrayElems
  :: Set JsIdent
  -> Boolean
  -> Array JsArrayElem
  -> Maybe
       { body :: Array JsStmt, needsMethodSafe :: Boolean, rebuild :: JsExpr -> Array JsArrayElem }
findInArrayElems mutated needsMethod elems = go 0 []
  where
  len = Array.length elems

  go i prefix
    | i >= len = Nothing
    | otherwise = case Array.index elems i of
        Just el ->
          let
            e = arrElemE el
            wrap = case el of
              JsArrayVal _ -> JsArrayVal
              JsArraySpread _ -> JsArraySpread
            rest = Array.drop (i + 1) elems
          in
            case findFirstIife mutated e of
              Just f ->
                Just
                  { body: f.body
                  , needsMethodSafe: needsMethod || f.needsMethodSafe
                  , rebuild: \x -> Array.snoc prefix (wrap (f.rebuild x)) <> rest
                  }
              Nothing
                | isImmutablePureExpr mutated e -> go (i + 1) (Array.snoc prefix el)
                | otherwise -> Nothing
        Nothing -> Nothing

findInObjElems
  :: Set JsIdent
  -> Array JsObjElem
  -> Maybe
       { body :: Array JsStmt, needsMethodSafe :: Boolean, rebuild :: JsExpr -> Array JsObjElem }
findInObjElems mutated elems = go 0 []
  where
  len = Array.length elems

  go i prefix
    | i >= len = Nothing
    | otherwise = case Array.index elems i of
        Just el ->
          let
            e = objElemE el
            wrap = case el of
              JsObjProp k _ -> JsObjProp k
              JsObjSpread _ -> JsObjSpread
            rest = Array.drop (i + 1) elems
          in
            case findFirstIife mutated e of
              Just f ->
                Just
                  { body: f.body
                  , needsMethodSafe: f.needsMethodSafe
                  , rebuild: \x -> Array.snoc prefix (wrap (f.rebuild x)) <> rest
                  }
              Nothing
                | isImmutablePureExpr mutated e -> go (i + 1) (Array.snoc prefix el)
                | otherwise -> Nothing
        Nothing -> Nothing

findInExprList
  :: Set JsIdent
  -> Array JsExpr
  -> Maybe { body :: Array JsStmt, needsMethodSafe :: Boolean, rebuild :: JsExpr -> Array JsExpr }
findInExprList mutated es = go 0 []
  where
  len = Array.length es

  go i prefix
    | i >= len = Nothing
    | otherwise = case Array.index es i of
        Just e ->
          let
            rest = Array.drop (i + 1) es
          in
            case findFirstIife mutated e of
              Just f ->
                Just
                  { body: f.body
                  , needsMethodSafe: f.needsMethodSafe
                  , rebuild: \x -> Array.snoc prefix (f.rebuild x) <> rest
                  }
              Nothing
                | isImmutablePureExpr mutated e -> go (i + 1) (Array.snoc prefix e)
                | otherwise -> Nothing
        Nothing -> Nothing

arrElemE :: JsArrayElem -> JsExpr
arrElemE = case _ of
  JsArrayVal e -> e
  JsArraySpread e -> e

objElemE :: JsObjElem -> JsExpr
objElemE = case _ of
  JsObjProp _ e -> e
  JsObjSpread e -> e
