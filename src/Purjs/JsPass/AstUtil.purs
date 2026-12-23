-- | Shared AST traversal, purity, free-variable, and substitution utilities for Purjs.JsPass.
module Purjs.JsPass.AstUtil
  ( isPureExpr
  , isSimpleAtom
  , localRefsInExpr
  , localRefsInStmt
  , localRefsInStmts
  , countLocalRefsExpr
  , countLocalRefsStmts
  , declaredInStmts
  , hasReturnInStmts
  , endsWithControlTransfer
  , substExpr
  , substStmts
  , mapBlocksBottomUp
  , mapExprsBottomUp
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all, any, foldl)
import Data.Maybe (Maybe(..), maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..), fst)
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

-- | Conservatively true when evaluating the expression has no observable side
-- | effects and cannot throw. Used by dead-local elimination and IIFE cleanup.
isPureExpr :: JsExpr -> Boolean
isPureExpr = case _ of
  JsVar _ -> true
  JsForeignVar _ -> true
  JsRuntimeRef _ -> true
  JsGlobal _ -> true
  JsInt _ -> true
  JsNumber _ -> true
  JsString _ -> true
  JsBool _ -> true
  JsNull -> true
  JsUndefined -> true
  JsArrow _ _ -> true
  JsPure _ -> true
  JsComment _ e -> isPureExpr e
  JsArray elems -> all isPureArrayElem elems
  JsObject elems -> all isPureObjElem elems
  JsProp (JsVar _) _ -> true
  JsProp (JsProp (JsVar _) _) _ -> true
  JsUnary JsDelete _ -> false
  JsUnary _ e -> isPureExpr e
  JsBinary _ a b -> isPureExpr a && isPureExpr b
  JsTernary c t f -> isPureExpr c && isPureExpr t && isPureExpr f
  _ -> false
  where
  isPureArrayElem = case _ of
    JsArrayVal e -> isPureExpr e
    JsArraySpread e -> isPureExpr e

  isPureObjElem = case _ of
    JsObjProp _ e -> isPureExpr e
    JsObjSpread e -> isPureExpr e

-- | True for zero-cost atomic expressions safe to duplicate freely.
isSimpleAtom :: JsExpr -> Boolean
isSimpleAtom = case _ of
  JsVar _ -> true
  JsInt _ -> true
  JsNumber _ -> true
  JsString _ -> true
  JsBool _ -> true
  JsNull -> true
  JsUndefined -> true
  JsComment _ e -> isSimpleAtom e
  _ -> false

localRefsInStmts :: Array JsStmt -> Set JsIdent
localRefsInStmts = foldl (\acc s -> Set.union acc (localRefsInStmt s)) Set.empty

localRefsInStmt :: JsStmt -> Set JsIdent
localRefsInStmt = case _ of
  JsConst bs ->
    foldl (\acc (Tuple _ e) -> Set.union acc (localRefsInExpr e)) Set.empty bs
  JsLet bs ->
    foldl
      ( \acc (Tuple _ mb) -> case mb of
          Nothing -> acc
          Just e -> Set.union acc (localRefsInExpr e)
      )
      Set.empty
      bs
  JsExprStmt e -> localRefsInExpr e
  JsReturn Nothing -> Set.empty
  JsReturn (Just e) -> localRefsInExpr e
  JsIf c t f ->
    Set.union (localRefsInExpr c) (Set.union (localRefsInStmts t) (localRefsInStmts f))
  JsWhile c b -> Set.union (localRefsInExpr c) (localRefsInStmts b)
  JsFor r ->
    let
      s1 = localRefsInExpr r.initExpr
      s2 = case r.endIdent of
        Nothing -> Set.empty
        Just (Tuple _ e) -> localRefsInExpr e
      s3 = Set.union (localRefsInExpr r.cond)
        (Set.union (localRefsInExpr r.step) (localRefsInStmts r.body))
    in
      Set.union s1 (Set.union s2 s3)
  JsForIn r ->
    Set.union (localRefsInExpr r.objExpr) (Set.delete r.keyIdent (localRefsInStmts r.body))
  JsContinue -> Set.empty
  JsBreak -> Set.empty

localRefsInExpr :: JsExpr -> Set JsIdent
localRefsInExpr = case _ of
  JsVar (Qualified Nothing id) -> Set.singleton id
  JsVar (Qualified (Just _) _) -> Set.empty
  JsForeignVar _ -> Set.empty
  JsRuntimeRef _ -> Set.empty
  JsRuntimeCall _ args -> foldl (\acc e -> Set.union acc (localRefsInExpr e)) Set.empty args
  JsGlobal _ -> Set.empty
  JsInt _ -> Set.empty
  JsNumber _ -> Set.empty
  JsString _ -> Set.empty
  JsBool _ -> Set.empty
  JsNull -> Set.empty
  JsUndefined -> Set.empty
  JsArray elems -> foldl (\acc el -> Set.union acc (refsArrayElem el)) Set.empty elems
  JsObject elems -> foldl (\acc el -> Set.union acc (refsObjElem el)) Set.empty elems
  JsProp e _ -> localRefsInExpr e
  JsIndex a b -> Set.union (localRefsInExpr a) (localRefsInExpr b)
  JsCall fn args ->
    foldl (\acc el -> Set.union acc (refsArrayElem el)) (localRefsInExpr fn) args
  JsNew fn args ->
    foldl (\acc el -> Set.union acc (refsArrayElem el)) (localRefsInExpr fn) args
  JsArrow params body ->
    let
      bound = Set.fromFoldable params
    in
      Set.difference (localRefsInStmts body) bound
  JsUnary _ e -> localRefsInExpr e
  JsBinary _ a b -> Set.union (localRefsInExpr a) (localRefsInExpr b)
  JsTernary c t f ->
    Set.union (localRefsInExpr c) (Set.union (localRefsInExpr t) (localRefsInExpr f))
  JsAssign a b -> Set.union (localRefsInExpr a) (localRefsInExpr b)
  JsSeq es -> foldl (\acc e -> Set.union acc (localRefsInExpr e)) Set.empty es
  JsPure e -> localRefsInExpr e
  JsComment _ e -> localRefsInExpr e
  where
  refsArrayElem = case _ of
    JsArrayVal e -> localRefsInExpr e
    JsArraySpread e -> localRefsInExpr e

  refsObjElem = case _ of
    JsObjProp _ e -> localRefsInExpr e
    JsObjSpread e -> localRefsInExpr e

countLocalRefsStmts :: JsIdent -> Array JsStmt -> Int
countLocalRefsStmts target = foldl (\acc s -> acc + countLocalRefsStmt target s) 0

countLocalRefsStmt :: JsIdent -> JsStmt -> Int
countLocalRefsStmt target = case _ of
  JsConst bs -> foldl (\acc (Tuple _ e) -> acc + countLocalRefsExpr target e) 0 bs
  JsLet bs -> foldl (\acc (Tuple _ mb) -> acc + maybe 0 (countLocalRefsExpr target) mb) 0 bs
  JsExprStmt e -> countLocalRefsExpr target e
  JsReturn Nothing -> 0
  JsReturn (Just e) -> countLocalRefsExpr target e
  JsIf c t f -> countLocalRefsExpr target c + countLocalRefsStmts target t + countLocalRefsStmts
    target
    f
  JsWhile c b -> countLocalRefsExpr target c + countLocalRefsStmts target b
  JsFor r ->
    countLocalRefsExpr target r.initExpr
      + maybe 0 (\(Tuple _ e) -> countLocalRefsExpr target e) r.endIdent
      + countLocalRefsExpr target r.cond
      + countLocalRefsExpr target r.step
      + countLocalRefsStmts target r.body
  JsForIn r ->
    countLocalRefsExpr target r.objExpr
      + if r.keyIdent == target then 0 else countLocalRefsStmts target r.body
  JsContinue -> 0
  JsBreak -> 0

countLocalRefsExpr :: JsIdent -> JsExpr -> Int
countLocalRefsExpr target = case _ of
  JsVar (Qualified Nothing id) -> if id == target then 1 else 0
  JsVar (Qualified (Just _) _) -> 0
  JsRuntimeCall _ args -> foldl (\acc e -> acc + countLocalRefsExpr target e) 0 args
  JsArray elems -> foldl (\acc el -> acc + countArr el) 0 elems
  JsObject elems -> foldl (\acc el -> acc + countObj el) 0 elems
  JsProp e _ -> countLocalRefsExpr target e
  JsIndex a b -> countLocalRefsExpr target a + countLocalRefsExpr target b
  JsCall fn args -> countLocalRefsExpr target fn + foldl (\acc el -> acc + countArr el) 0 args
  JsNew fn args -> countLocalRefsExpr target fn + foldl (\acc el -> acc + countArr el) 0 args
  JsArrow params body ->
    if Array.elem target params then 0 else countLocalRefsStmts target body
  JsUnary _ e -> countLocalRefsExpr target e
  JsBinary _ a b -> countLocalRefsExpr target a + countLocalRefsExpr target b
  JsTernary c t f ->
    countLocalRefsExpr target c + countLocalRefsExpr target t + countLocalRefsExpr target f
  JsAssign a b -> countLocalRefsExpr target a + countLocalRefsExpr target b
  JsSeq es -> foldl (\acc e -> acc + countLocalRefsExpr target e) 0 es
  JsPure e -> countLocalRefsExpr target e
  JsComment _ e -> countLocalRefsExpr target e
  _ -> 0
  where
  countArr = case _ of
    JsArrayVal e -> countLocalRefsExpr target e
    JsArraySpread e -> countLocalRefsExpr target e

  countObj = case _ of
    JsObjProp _ e -> countLocalRefsExpr target e
    JsObjSpread e -> countLocalRefsExpr target e

-- | Top-level `const`/`let` names declared directly in a statement list.
declaredInStmts :: Array JsStmt -> Set JsIdent
declaredInStmts = foldl step Set.empty
  where
  step acc = case _ of
    JsConst bs -> foldl (\s (Tuple id _) -> Set.insert id s) acc bs
    JsLet bs -> foldl (\s (Tuple id _) -> Set.insert id s) acc bs
    _ -> acc

-- | True if any `JsReturn` occurs directly in the statements (not inside nested `JsArrow`).
hasReturnInStmts :: Array JsStmt -> Boolean
hasReturnInStmts = any hasRet
  where
  hasRet = case _ of
    JsReturn _ -> true
    JsIf _ t f -> hasReturnInStmts t || hasReturnInStmts f
    JsWhile _ b -> hasReturnInStmts b
    JsFor r -> hasReturnInStmts r.body
    JsForIn r -> hasReturnInStmts r.body
    _ -> false

-- | True if execution cannot fall through past the end of this statement list.
endsWithControlTransfer :: Array JsStmt -> Boolean
endsWithControlTransfer stmts = case Array.last stmts of
  Just (JsReturn _) -> true
  Just JsContinue -> true
  Just JsBreak -> true
  Just (JsExprStmt (JsRuntimeCall "fail" [])) -> true
  Just (JsConst bs) | [ Tuple _ (JsRuntimeCall "fail" []) ] <- NonEmptyArray.toArray bs -> true
  Just (JsIf _ t f) ->
    not (Array.null f) && endsWithControlTransfer t && endsWithControlTransfer f
  _ -> false

substStmts :: JsIdent -> JsExpr -> Array JsStmt -> Array JsStmt
substStmts target replacement stmts = (foldl step { active: true, out: [] } stmts).out
  where
  step acc stmt
    | not acc.active = acc { out = Array.snoc acc.out stmt }
    | otherwise = case stmt of
        JsConst bs ->
          let
            res = foldl
              ( \a (Tuple id e) ->
                  let
                    e' = if a.active then substExpr target replacement e else e
                    active' = a.active && id /= target
                  in
                    { active: active', items: Array.snoc a.items (Tuple id e') }
              )
              { active: true, items: [] }
              (NonEmptyArray.toArray bs)
          in
            case NonEmptyArray.fromArray res.items of
              Just bs' -> { active: res.active, out: Array.snoc acc.out (JsConst bs') }
              Nothing -> acc
        JsLet bs ->
          let
            res = foldl
              ( \a (Tuple id mb) ->
                  let
                    mb' = if a.active then map (substExpr target replacement) mb else mb
                    active' = a.active && id /= target
                  in
                    { active: active', items: Array.snoc a.items (Tuple id mb') }
              )
              { active: true, items: [] }
              (NonEmptyArray.toArray bs)
          in
            case NonEmptyArray.fromArray res.items of
              Just bs' -> { active: res.active, out: Array.snoc acc.out (JsLet bs') }
              Nothing -> acc
        JsExprStmt e ->
          acc { out = Array.snoc acc.out (JsExprStmt (substExpr target replacement e)) }
        JsReturn mb ->
          acc { out = Array.snoc acc.out (JsReturn (map (substExpr target replacement) mb)) }
        JsIf c t f ->
          acc
            { out = Array.snoc acc.out
                ( JsIf (substExpr target replacement c)
                    (substStmts target replacement t)
                    (substStmts target replacement f)
                )
            }
        JsWhile c b ->
          acc
            { out = Array.snoc acc.out
                (JsWhile (substExpr target replacement c) (substStmts target replacement b))
            }
        JsFor r ->
          let
            initE' = substExpr target replacement r.initExpr
            endId' = map (\(Tuple id e) -> Tuple id (substExpr target replacement e)) r.endIdent
            shadowed = r.initIdent == target || (map fst r.endIdent == Just target)
            r' =
              if shadowed then r { initExpr = initE', endIdent = endId' }
              else r
                { initExpr = initE'
                , endIdent = endId'
                , cond = substExpr target replacement r.cond
                , step = substExpr target replacement r.step
                , body = substStmts target replacement r.body
                }
          in
            acc { out = Array.snoc acc.out (JsFor r') }
        JsForIn r ->
          let
            objE' = substExpr target replacement r.objExpr
            body' = if r.keyIdent == target then r.body else substStmts target replacement r.body
          in
            acc { out = Array.snoc acc.out (JsForIn r { objExpr = objE', body = body' }) }
        JsContinue -> acc { out = Array.snoc acc.out JsContinue }
        JsBreak -> acc { out = Array.snoc acc.out JsBreak }

substExpr :: JsIdent -> JsExpr -> JsExpr -> JsExpr
substExpr target replacement = go
  where
  go = case _ of
    JsVar (Qualified Nothing id) | id == target -> replacement
    JsRuntimeCall h args -> JsRuntimeCall h (map go args)
    JsArray elems -> JsArray (map goArr elems)
    JsObject elems -> JsObject (map goObj elems)
    JsProp e p -> JsProp (go e) p
    JsIndex a b -> JsIndex (go a) (go b)
    JsCall fn args -> JsCall (go fn) (map goArr args)
    JsNew fn args -> JsNew (go fn) (map goArr args)
    JsArrow params body ->
      if Array.elem target params then JsArrow params body
      else JsArrow params (substStmts target replacement body)
    JsUnary op e -> JsUnary op (go e)
    JsBinary op a b -> JsBinary op (go a) (go b)
    JsTernary c t f -> JsTernary (go c) (go t) (go f)
    JsAssign a b -> JsAssign (go a) (go b)
    JsSeq es -> JsSeq (map go es)
    JsPure e -> JsPure (go e)
    JsComment l e -> JsComment l (go e)
    other -> other

  goArr = case _ of
    JsArrayVal e -> JsArrayVal (go e)
    JsArraySpread e -> JsArraySpread (go e)

  goObj = case _ of
    JsObjProp k e -> JsObjProp k (go e)
    JsObjSpread e -> JsObjSpread (go e)

-- | Apply a statement-block rewrite bottom-up across all nested function bodies
-- | and control-flow blocks (does NOT apply `f` to the top-level module list
-- | itself unless requested via `applyTopLevel`).
mapBlocksBottomUp :: Boolean -> (Array JsStmt -> Array JsStmt) -> Array JsStmt -> Array JsStmt
mapBlocksBottomUp applyTopLevel f stmts =
  let
    descended = map descendStmt stmts
  in
    if applyTopLevel then f descended else descended
  where
  descendBlock bs = f (map descendStmt bs)

  descendStmt = case _ of
    JsConst bs -> JsConst (map (\(Tuple id e) -> Tuple id (descendExpr e)) bs)
    JsLet bs -> JsLet (map (\(Tuple id mb) -> Tuple id (map descendExpr mb)) bs)
    JsExprStmt e -> JsExprStmt (descendExpr e)
    JsReturn mb -> JsReturn (map descendExpr mb)
    JsIf c t el -> JsIf (descendExpr c) (descendBlock t) (descendBlock el)
    JsWhile c b -> JsWhile (descendExpr c) (descendBlock b)
    JsFor r -> JsFor r
      { initExpr = descendExpr r.initExpr
      , endIdent = map (\(Tuple id e) -> Tuple id (descendExpr e)) r.endIdent
      , cond = descendExpr r.cond
      , step = descendExpr r.step
      , body = descendBlock r.body
      }
    JsForIn r -> JsForIn r { objExpr = descendExpr r.objExpr, body = descendBlock r.body }
    JsContinue -> JsContinue
    JsBreak -> JsBreak

  descendExpr = case _ of
    JsRuntimeCall h args -> JsRuntimeCall h (map descendExpr args)
    JsArray elems -> JsArray (map descendArr elems)
    JsObject elems -> JsObject (map descendObj elems)
    JsProp e p -> JsProp (descendExpr e) p
    JsIndex a b -> JsIndex (descendExpr a) (descendExpr b)
    JsCall fn args -> JsCall (descendExpr fn) (map descendArr args)
    JsNew fn args -> JsNew (descendExpr fn) (map descendArr args)
    JsArrow params body -> JsArrow params (descendBlock body)
    JsUnary op e -> JsUnary op (descendExpr e)
    JsBinary op a b -> JsBinary op (descendExpr a) (descendExpr b)
    JsTernary c t el -> JsTernary (descendExpr c) (descendExpr t) (descendExpr el)
    JsAssign a b -> JsAssign (descendExpr a) (descendExpr b)
    JsSeq es -> JsSeq (map descendExpr es)
    JsPure e -> JsPure (descendExpr e)
    JsComment l e -> JsComment l (descendExpr e)
    other -> other

  descendArr = case _ of
    JsArrayVal e -> JsArrayVal (descendExpr e)
    JsArraySpread e -> JsArraySpread (descendExpr e)

  descendObj = case _ of
    JsObjProp k e -> JsObjProp k (descendExpr e)
    JsObjSpread e -> JsObjSpread (descendExpr e)

-- | Apply an expression rewrite bottom-up across all statements and sub-expressions.
mapExprsBottomUp :: (JsExpr -> JsExpr) -> Array JsStmt -> Array JsStmt
mapExprsBottomUp f = map goStmt
  where
  goStmt = case _ of
    JsConst bs -> JsConst (map (\(Tuple id e) -> Tuple id (goExpr e)) bs)
    JsLet bs -> JsLet (map (\(Tuple id mb) -> Tuple id (map goExpr mb)) bs)
    JsExprStmt e -> JsExprStmt (goExpr e)
    JsReturn mb -> JsReturn (map goExpr mb)
    JsIf c t el -> JsIf (goExpr c) (map goStmt t) (map goStmt el)
    JsWhile c b -> JsWhile (goExpr c) (map goStmt b)
    JsFor r -> JsFor r
      { initExpr = goExpr r.initExpr
      , endIdent = map (\(Tuple id e) -> Tuple id (goExpr e)) r.endIdent
      , cond = goExpr r.cond
      , step = goExpr r.step
      , body = map goStmt r.body
      }
    JsForIn r -> JsForIn r { objExpr = goExpr r.objExpr, body = map goStmt r.body }
    other -> other

  goExpr expr = f case expr of
    JsRuntimeCall h args -> JsRuntimeCall h (map goExpr args)
    JsArray elems -> JsArray (map goArr elems)
    JsObject elems -> JsObject (map goObj elems)
    JsProp e p -> JsProp (goExpr e) p
    JsIndex a b -> JsIndex (goExpr a) (goExpr b)
    JsCall fn args -> JsCall (goExpr fn) (map goArr args)
    JsNew fn args -> JsNew (goExpr fn) (map goArr args)
    JsArrow params body -> JsArrow params (map goStmt body)
    JsUnary op e -> JsUnary op (goExpr e)
    JsBinary op a b -> JsBinary op (goExpr a) (goExpr b)
    JsTernary c t el -> JsTernary (goExpr c) (goExpr t) (goExpr el)
    JsAssign a b -> JsAssign (goExpr a) (goExpr b)
    JsSeq es -> JsSeq (map goExpr es)
    JsPure e -> JsPure (goExpr e)
    JsComment l e -> JsComment l (goExpr e)
    other -> other

  goArr = case _ of
    JsArrayVal e -> JsArrayVal (goExpr e)
    JsArraySpread e -> JsArraySpread (goExpr e)

  goObj = case _ of
    JsObjProp k e -> JsObjProp k (goExpr e)
    JsObjSpread e -> JsObjSpread (goExpr e)
