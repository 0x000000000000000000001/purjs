-- | Short-circuit and conditional-branch pure-const IIFE lowering for
-- | `Purjs.JsPass.IifeSimplify`.
-- | Rewrites `a && (() => { const x = e; return body; })()` (and `||`, ternary
-- | branches) by hoisting `let $x;` before the enclosing statement and lowering
-- | the IIFE in-place to `(($x = e), body)`, preserving exact short-circuit
-- | evaluation order and single evaluation without allocating closures.
module Purjs.JsPass.IifeSimplify.ShortCircuit
  ( tryHoistShortCircuitIife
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
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  , identToString
  )
import Purjs.JsPass.AstUtil (localRefsInStmt, substExpr)
import Purjs.JsPass.Scope (allBoundInExpr, pickFresh)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type ShortCircuitOut =
  { prefix :: Array JsStmt
  , stmt :: JsStmt
  }

type FoundSc =
  { binds :: Array (Tuple JsIdent JsExpr)
  , retExpr :: JsExpr
  , rebuild :: JsExpr -> JsStmt
  }

type FoundScExpr =
  { binds :: Array (Tuple JsIdent JsExpr)
  , retExpr :: JsExpr
  , rebuild :: JsExpr -> JsExpr
  }

tryHoistShortCircuitIife :: Set JsIdent -> Set JsIdent -> JsStmt -> Maybe ShortCircuitOut
tryHoistShortCircuitIife forbidden used stmt = do
  found <- findScInStmt stmt
  let
    extraRefs = localRefsInStmt (found.rebuild JsUndefined)
    allUsed0 = Set.unions [ forbidden, used, extraRefs, allBoundInExpr found.retExpr ]
    step acc (Tuple origId rhs) =
      let
        rhs' = applyRenames acc.renames rhs
        freshId = pickFresh acc.used (identToString origId)
      in
        { used: Set.insert freshId acc.used
        , renames: Array.snoc acc.renames (Tuple origId freshId)
        , assigns: Array.snoc acc.assigns (JsAssign (JsVar (Qualified Nothing freshId)) rhs')
        , lets: Array.snoc acc.lets (Tuple freshId Nothing)
        }
    st = foldl step { used: allUsed0, renames: [], assigns: [], lets: [] } found.binds
    retExpr' = applyRenames st.renames found.retExpr
    seqExpr = JsSeq (Array.snoc st.assigns retExpr')
  letsNe <- NonEmptyArray.fromArray st.lets
  Just { prefix: [ JsLet letsNe ], stmt: found.rebuild seqExpr }

applyRenames :: Array (Tuple JsIdent JsIdent) -> JsExpr -> JsExpr
applyRenames renames e =
  foldl (\acc (Tuple oldId newId) -> substExpr oldId (JsVar (Qualified Nothing newId)) acc) e
    renames

findScInStmt :: JsStmt -> Maybe FoundSc
findScInStmt = case _ of
  JsConst bs | [ Tuple id rhs ] <- NonEmptyArray.toArray bs ->
    map (\f -> f { rebuild = \e -> JsConst (NonEmptyArray.singleton (Tuple id (f.rebuild e))) })
      (findScInExpr false rhs)
  JsReturn (Just rhs) ->
    map (\f -> f { rebuild = \e -> JsReturn (Just (f.rebuild e)) }) (findScInExpr false rhs)
  JsExprStmt rhs ->
    map (\f -> f { rebuild = \e -> JsExprStmt (f.rebuild e) }) (findScInExpr false rhs)
  JsIf cond t f ->
    map (\r -> r { rebuild = \e -> JsIf (r.rebuild e) t f }) (findScInExpr false cond)
  _ -> Nothing

matchConstOnlyIife :: JsExpr -> Maybe { binds :: Array (Tuple JsIdent JsExpr), retExpr :: JsExpr }
matchConstOnlyIife = case _ of
  JsCall (JsArrow [] body) [] -> do
    { init, last } <- Array.unsnoc body
    retExpr <- case last of
      JsReturn (Just e) -> Just e
      _ -> Nothing
    if Array.null init || Array.length init > 4 || exprHasArrow retExpr then Nothing
    else do
      binds <- collectConstBinds init
      if Array.null binds || Array.length binds > 4 then Nothing
      else Just { binds, retExpr }
  _ -> Nothing

collectConstBinds :: Array JsStmt -> Maybe (Array (Tuple JsIdent JsExpr))
collectConstBinds = foldl step (Just [])
  where
  step acc stmt = do
    prev <- acc
    case stmt of
      JsConst bs ->
        let
          arr = NonEmptyArray.toArray bs
        in
          if Array.any (\(Tuple _ e) -> exprHasArrow e) arr then Nothing
          else Just (prev <> arr)
      _ -> Nothing

exprHasArrow :: JsExpr -> Boolean
exprHasArrow = case _ of
  JsArrow _ _ -> true
  JsUnary _ e -> exprHasArrow e
  JsBinary _ a b -> exprHasArrow a || exprHasArrow b
  JsTernary c t f -> exprHasArrow c || exprHasArrow t || exprHasArrow f
  JsProp e _ -> exprHasArrow e
  JsIndex a b -> exprHasArrow a || exprHasArrow b
  JsCall fn args -> exprHasArrow fn || Array.any (exprHasArrow <<< arrE) args
  JsNew fn args -> exprHasArrow fn || Array.any (exprHasArrow <<< arrE) args
  JsRuntimeCall _ args -> Array.any exprHasArrow args
  JsIntrinsic _ args -> Array.any exprHasArrow args
  JsArray es -> Array.any (exprHasArrow <<< arrE) es
  JsObject es -> Array.any (exprHasArrow <<< objE) es
  JsAssign a b -> exprHasArrow a || exprHasArrow b
  JsSeq es -> Array.any exprHasArrow es
  JsPure e -> exprHasArrow e
  JsComment _ e -> exprHasArrow e
  _ -> false
  where
  arrE = case _ of
    JsArrayVal e -> e
    JsArraySpread e -> e

  objE = case _ of
    JsObjProp _ e -> e
    JsObjSpread e -> e

findScInExpr :: Boolean -> JsExpr -> Maybe FoundScExpr
findScInExpr inCond expr =
  if inCond then
    case matchConstOnlyIife expr of
      Just { binds, retExpr } -> Just { binds, retExpr, rebuild: identity }
      Nothing -> descend expr
  else descend expr
  where
  descend = case _ of
    JsUnary op e ->
      map (\f -> f { rebuild = JsUnary op <<< f.rebuild }) (findScInExpr inCond e)
    JsBinary op a b ->
      let
        isSc = op == JsAnd || op == JsOr
      in
        case findScInExpr inCond a of
          Just f -> Just (f { rebuild = \e -> JsBinary op (f.rebuild e) b })
          Nothing ->
            map (\f -> f { rebuild = \e -> JsBinary op a (f.rebuild e) })
              (findScInExpr (inCond || isSc) b)
    JsTernary c t f -> case findScInExpr inCond c of
      Just r -> Just (r { rebuild = \e -> JsTernary (r.rebuild e) t f })
      Nothing -> case findScInExpr true t of
        Just r -> Just (r { rebuild = \e -> JsTernary c (r.rebuild e) f })
        Nothing ->
          map (\r -> r { rebuild = \e -> JsTernary c t (r.rebuild e) }) (findScInExpr true f)
    JsProp e p ->
      map (\f -> f { rebuild = \x -> JsProp (f.rebuild x) p }) (findScInExpr inCond e)
    JsIndex a b -> case findScInExpr inCond a of
      Just f -> Just (f { rebuild = \e -> JsIndex (f.rebuild e) b })
      Nothing ->
        map (\f -> f { rebuild = \e -> JsIndex a (f.rebuild e) }) (findScInExpr inCond b)
    JsAssign lhs rhs ->
      map (\f -> f { rebuild = JsAssign lhs <<< f.rebuild }) (findScInExpr inCond rhs)
    JsCall fn args -> case findScInExpr inCond fn of
      Just f -> Just (f { rebuild = \e -> JsCall (f.rebuild e) args })
      Nothing ->
        map (\f -> f { rebuild = JsCall fn <<< f.rebuild }) (findScInArrayElems inCond args)
    JsRuntimeCall h args ->
      map (\f -> f { rebuild = JsRuntimeCall h <<< f.rebuild }) (findScInList inCond args)
    JsIntrinsic op args ->
      map (\f -> f { rebuild = JsIntrinsic op <<< f.rebuild }) (findScInList inCond args)
    JsArray elems ->
      map (\f -> f { rebuild = JsArray <<< f.rebuild }) (findScInArrayElems inCond elems)
    JsObject elems ->
      map (\f -> f { rebuild = JsObject <<< f.rebuild }) (findScInObjElems inCond elems)
    JsComment l e ->
      map (\f -> f { rebuild = JsComment l <<< f.rebuild }) (findScInExpr inCond e)
    _ -> Nothing

findScInArrayElems
  :: Boolean
  -> Array JsArrayElem
  -> Maybe
       { binds :: Array (Tuple JsIdent JsExpr)
       , retExpr :: JsExpr
       , rebuild :: JsExpr -> Array JsArrayElem
       }
findScInArrayElems inCond elems = go 0 []
  where
  len = Array.length elems
  go i pfx
    | i >= len = Nothing
    | otherwise = case Array.index elems i of
        Just el ->
          let
            Tuple e wrap = case el of
              JsArrayVal x -> Tuple x JsArrayVal
              JsArraySpread x -> Tuple x JsArraySpread
            rest = Array.drop (i + 1) elems
          in
            case findScInExpr inCond e of
              Just f ->
                Just
                  { binds: f.binds
                  , retExpr: f.retExpr
                  , rebuild: \x -> Array.snoc pfx (wrap (f.rebuild x)) <> rest
                  }
              Nothing -> go (i + 1) (Array.snoc pfx el)
        Nothing -> Nothing

findScInObjElems
  :: Boolean
  -> Array JsObjElem
  -> Maybe
       { binds :: Array (Tuple JsIdent JsExpr)
       , retExpr :: JsExpr
       , rebuild :: JsExpr -> Array JsObjElem
       }
findScInObjElems inCond elems = go 0 []
  where
  len = Array.length elems
  go i pfx
    | i >= len = Nothing
    | otherwise = case Array.index elems i of
        Just el ->
          let
            Tuple e wrap = case el of
              JsObjProp k x -> Tuple x (JsObjProp k)
              JsObjSpread x -> Tuple x JsObjSpread
            rest = Array.drop (i + 1) elems
          in
            case findScInExpr inCond e of
              Just f ->
                Just
                  { binds: f.binds
                  , retExpr: f.retExpr
                  , rebuild: \x -> Array.snoc pfx (wrap (f.rebuild x)) <> rest
                  }
              Nothing -> go (i + 1) (Array.snoc pfx el)
        Nothing -> Nothing

findScInList
  :: Boolean
  -> Array JsExpr
  -> Maybe
       { binds :: Array (Tuple JsIdent JsExpr)
       , retExpr :: JsExpr
       , rebuild :: JsExpr -> Array JsExpr
       }
findScInList inCond es = go 0 []
  where
  len = Array.length es
  go i pfx
    | i >= len = Nothing
    | otherwise = case Array.index es i of
        Just e ->
          let
            rest = Array.drop (i + 1) es
          in
            case findScInExpr inCond e of
              Just f ->
                Just
                  { binds: f.binds
                  , retExpr: f.retExpr
                  , rebuild: \x -> Array.snoc pfx (f.rebuild x) <> rest
                  }
              Nothing -> go (i + 1) (Array.snoc pfx e)
        Nothing -> Nothing
