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
  , mapArrayOpt
  , mapBlocksBottomUp
  , mapBlocksBottomUpOpt
  , mapExprsBottomUp
  , mapExprsBottomUpOpt
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all, any, foldl)
import Data.Maybe (Maybe(..), fromMaybe, maybe)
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
localRefsInStmts stmts = addLocalRefsStmts Set.empty stmts

localRefsInStmt :: JsStmt -> Set JsIdent
localRefsInStmt stmt = addLocalRefsStmt Set.empty stmt

localRefsInExpr :: JsExpr -> Set JsIdent
localRefsInExpr expr = addLocalRefsExpr Set.empty expr

addLocalRefsStmts :: Set JsIdent -> Array JsStmt -> Set JsIdent
addLocalRefsStmts acc stmts = foldl addLocalRefsStmt acc stmts

addLocalRefsStmt :: Set JsIdent -> JsStmt -> Set JsIdent
addLocalRefsStmt acc = case _ of
  JsConst bs ->
    foldl (\a (Tuple _ e) -> addLocalRefsExpr a e) acc bs
  JsLet bs ->
    foldl
      ( \a (Tuple _ mb) -> case mb of
          Nothing -> a
          Just e -> addLocalRefsExpr a e
      )
      acc
      bs
  JsExprStmt e -> addLocalRefsExpr acc e
  JsReturn Nothing -> acc
  JsReturn (Just e) -> addLocalRefsExpr acc e
  JsIf c t f ->
    addLocalRefsStmts (addLocalRefsStmts (addLocalRefsExpr acc c) t) f
  JsWhile c b -> addLocalRefsStmts (addLocalRefsExpr acc c) b
  JsFor r ->
    let
      a1 = addLocalRefsExpr acc r.initExpr
      a2 = case r.endIdent of
        Nothing -> a1
        Just (Tuple _ e) -> addLocalRefsExpr a1 e
    in
      addLocalRefsStmts (addLocalRefsExpr (addLocalRefsExpr a2 r.cond) r.step) r.body
  JsForIn r ->
    let
      a1 = addLocalRefsExpr acc r.objExpr
      inner = addLocalRefsStmts Set.empty r.body
      pruned = Set.delete r.keyIdent inner
    in
      if Set.isEmpty pruned then a1 else Set.union a1 pruned
  JsLabeled _ b -> addLocalRefsStmts acc b
  _ -> acc

addLocalRefsExpr :: Set JsIdent -> JsExpr -> Set JsIdent
addLocalRefsExpr acc = case _ of
  JsVar (Qualified Nothing id) ->
    if Set.member id acc then acc else Set.insert id acc
  JsRuntimeCall _ args -> foldl addLocalRefsExpr acc args
  JsArray elems -> foldl addArr acc elems
  JsObject elems -> foldl addObj acc elems
  JsProp e _ -> addLocalRefsExpr acc e
  JsIndex a b -> addLocalRefsExpr (addLocalRefsExpr acc a) b
  JsCall fn args -> foldl addArr (addLocalRefsExpr acc fn) args
  JsNew fn args -> foldl addArr (addLocalRefsExpr acc fn) args
  JsArrow params body ->
    if Array.null params then
      addLocalRefsStmts acc body
    else
      let
        inner = addLocalRefsStmts Set.empty body
        pruned = foldl (\s p -> Set.delete p s) inner params
      in
        if Set.isEmpty pruned then acc else Set.union acc pruned
  JsUnary _ e -> addLocalRefsExpr acc e
  JsBinary _ a b -> addLocalRefsExpr (addLocalRefsExpr acc a) b
  JsTernary c t f -> addLocalRefsExpr (addLocalRefsExpr (addLocalRefsExpr acc c) t) f
  JsAssign a b -> addLocalRefsExpr (addLocalRefsExpr acc a) b
  JsSeq es -> foldl addLocalRefsExpr acc es
  JsPure e -> addLocalRefsExpr acc e
  JsComment _ e -> addLocalRefsExpr acc e
  _ -> acc
  where
  addArr a = case _ of
    JsArrayVal e -> addLocalRefsExpr a e
    JsArraySpread e -> addLocalRefsExpr a e

  addObj a = case _ of
    JsObjProp _ e -> addLocalRefsExpr a e
    JsObjSpread e -> addLocalRefsExpr a e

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
  JsLabeled _ b -> countLocalRefsStmts target b
  _ -> 0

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
    JsLabeled _ b -> hasReturnInStmts b
    _ -> false

-- | True if execution cannot fall through past the end of this statement list.
endsWithControlTransfer :: Array JsStmt -> Boolean
endsWithControlTransfer stmts = case Array.last stmts of
  Just (JsReturn _) -> true
  Just JsContinue -> true
  Just JsBreak -> true
  Just (JsBreakLabel _) -> true
  Just (JsExprStmt (JsRuntimeCall "fail" [])) -> true
  Just (JsConst bs) | [ Tuple _ (JsRuntimeCall "fail" []) ] <- NonEmptyArray.toArray bs -> true
  Just (JsIf _ t f) ->
    not (Array.null f) && endsWithControlTransfer t && endsWithControlTransfer f
  _ -> false

substStmts :: JsIdent -> JsExpr -> Array JsStmt -> Array JsStmt
substStmts target replacement stmts =
  if Set.member target (declaredInStmts stmts) then stmts
  else map substStmt stmts
  where
  substStmt = case _ of
    JsConst bs ->
      JsConst (map (\(Tuple id e) -> Tuple id (substExpr target replacement e)) bs)
    JsLet bs ->
      JsLet (map (\(Tuple id mb) -> Tuple id (map (substExpr target replacement) mb)) bs)
    JsExprStmt e ->
      JsExprStmt (substExpr target replacement e)
    JsReturn mb ->
      JsReturn (map (substExpr target replacement) mb)
    JsIf c t f ->
      JsIf (substExpr target replacement c)
        (substStmts target replacement t)
        (substStmts target replacement f)
    JsWhile c b ->
      JsWhile (substExpr target replacement c) (substStmts target replacement b)
    JsFor r ->
      let
        initE' = substExpr target replacement r.initExpr
        endId' = map (\(Tuple id e) -> Tuple id (substExpr target replacement e)) r.endIdent
        shadowed = r.initIdent == target || (map fst r.endIdent == Just target)
      in
        if shadowed then JsFor r { initExpr = initE', endIdent = endId' }
        else JsFor r
          { initExpr = initE'
          , endIdent = endId'
          , cond = substExpr target replacement r.cond
          , step = substExpr target replacement r.step
          , body = substStmts target replacement r.body
          }
    JsForIn r ->
      let
        objE' = substExpr target replacement r.objExpr
        body' = if r.keyIdent == target then r.body else substStmts target replacement r.body
      in
        JsForIn r { objExpr = objE', body = body' }
    JsLabeled l b -> JsLabeled l (substStmts target replacement b)
    other -> other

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

-- | Sharing-preserving array map: returns `Nothing` with zero allocations when
-- | no element changes, and copies the unchanged prefix only on the first hit.
mapArrayOpt :: forall a. (a -> Maybe a) -> Array a -> Maybe (Array a)
mapArrayOpt f xs = case xs of
  [] -> Nothing
  [ a ] -> case f a of
    Nothing -> Nothing
    Just a' -> Just [ a' ]
  [ a, b ] -> case f a, f b of
    Nothing, Nothing -> Nothing
    Just a', Nothing -> Just [ a', b ]
    Nothing, Just b' -> Just [ a, b' ]
    Just a', Just b' -> Just [ a', b' ]
  _ ->
    let
      n = Array.length xs
      scan i =
        if i >= n then Nothing
        else case Array.index xs i of
          Nothing -> Nothing
          Just x -> case f x of
            Nothing -> scan (i + 1)
            Just x' ->
              let
                prefix = Array.slice 0 i xs
                fill j acc =
                  if j >= n then acc
                  else case Array.index xs j of
                    Nothing -> acc
                    Just y -> fill (j + 1) (Array.snoc acc (fromMaybe y (f y)))
              in
                Just (fill (i + 1) (Array.snoc prefix x'))
    in
      scan 0

mapNeaOpt
  :: forall a
   . (a -> Maybe a)
  -> NonEmptyArray.NonEmptyArray a
  -> Maybe (NonEmptyArray.NonEmptyArray a)
mapNeaOpt f xs =
  case mapArrayOpt f (NonEmptyArray.toArray xs) of
    Nothing -> Nothing
    Just arr' -> NonEmptyArray.fromArray arr'

mapMaybeOpt :: forall a. (a -> Maybe a) -> Maybe a -> Maybe (Maybe a)
mapMaybeOpt _ Nothing = Nothing
mapMaybeOpt f (Just a) = map Just (f a)

mapTupleSndOpt :: forall a b. (b -> Maybe b) -> Tuple a b -> Maybe (Tuple a b)
mapTupleSndOpt f (Tuple a b) = case f b of
  Nothing -> Nothing
  Just b' -> Just (Tuple a b')

mapTupleMaybeSndOpt :: forall a b. (b -> Maybe b) -> Tuple a (Maybe b) -> Maybe (Tuple a (Maybe b))
mapTupleMaybeSndOpt _ (Tuple _ Nothing) = Nothing
mapTupleMaybeSndOpt f (Tuple a (Just b)) = case f b of
  Nothing -> Nothing
  Just b' -> Just (Tuple a (Just b'))

-- | Sharing-preserving bottom-up block traversal: returns `Nothing` with zero
-- | AST allocations whenever neither children nor `f` modify any block.
mapBlocksBottomUpOpt
  :: Boolean -> (Array JsStmt -> Maybe (Array JsStmt)) -> Array JsStmt -> Maybe (Array JsStmt)
mapBlocksBottomUpOpt applyTopLevel f stmts =
  case mapArrayOpt descendStmt stmts of
    Nothing -> if applyTopLevel then f stmts else Nothing
    Just descended ->
      if applyTopLevel then Just (fromMaybe descended (f descended))
      else Just descended
  where
  descendBlock bs = case mapArrayOpt descendStmt bs of
    Nothing -> f bs
    Just bs' -> Just (fromMaybe bs' (f bs'))

  descendStmt = case _ of
    JsConst bs -> map JsConst (mapNeaOpt (mapTupleSndOpt descendExpr) bs)
    JsLet bs -> map JsLet (mapNeaOpt (mapTupleMaybeSndOpt descendExpr) bs)
    JsExprStmt e -> map JsExprStmt (descendExpr e)
    JsReturn mb -> map JsReturn (mapMaybeOpt descendExpr mb)
    JsIf c t el -> case descendExpr c, descendBlock t, descendBlock el of
      Nothing, Nothing, Nothing -> Nothing
      mc, mt, mel -> Just (JsIf (fromMaybe c mc) (fromMaybe t mt) (fromMaybe el mel))
    JsWhile c b -> case descendExpr c, descendBlock b of
      Nothing, Nothing -> Nothing
      mc, mb -> Just (JsWhile (fromMaybe c mc) (fromMaybe b mb))
    JsFor r ->
      let
        mi = descendExpr r.initExpr
        me = mapMaybeOpt (mapTupleSndOpt descendExpr) r.endIdent
        mc = descendExpr r.cond
        ms = descendExpr r.step
        mb = descendBlock r.body
      in
        case mi, me, mc, ms, mb of
          Nothing, Nothing, Nothing, Nothing, Nothing -> Nothing
          _, _, _, _, _ ->
            Just
              ( JsFor r
                  { initExpr = fromMaybe r.initExpr mi
                  , endIdent = fromMaybe r.endIdent me
                  , cond = fromMaybe r.cond mc
                  , step = fromMaybe r.step ms
                  , body = fromMaybe r.body mb
                  }
              )
    JsForIn r -> case descendExpr r.objExpr, descendBlock r.body of
      Nothing, Nothing -> Nothing
      mo, mb ->
        Just (JsForIn r { objExpr = fromMaybe r.objExpr mo, body = fromMaybe r.body mb })
    JsLabeled l b -> map (JsLabeled l) (descendBlock b)
    _ -> Nothing

  descendExpr = case _ of
    JsRuntimeCall h args -> map (JsRuntimeCall h) (mapArrayOpt descendExpr args)
    JsArray elems -> map JsArray (mapArrayOpt descendArr elems)
    JsObject elems -> map JsObject (mapArrayOpt descendObj elems)
    JsProp e p -> map (\e' -> JsProp e' p) (descendExpr e)
    JsIndex a b -> case descendExpr a, descendExpr b of
      Nothing, Nothing -> Nothing
      ma, mb -> Just (JsIndex (fromMaybe a ma) (fromMaybe b mb))
    JsCall fn args -> case descendExpr fn, mapArrayOpt descendArr args of
      Nothing, Nothing -> Nothing
      mfn, margs -> Just (JsCall (fromMaybe fn mfn) (fromMaybe args margs))
    JsNew fn args -> case descendExpr fn, mapArrayOpt descendArr args of
      Nothing, Nothing -> Nothing
      mfn, margs -> Just (JsNew (fromMaybe fn mfn) (fromMaybe args margs))
    JsArrow params body -> map (JsArrow params) (descendBlock body)
    JsUnary op e -> map (JsUnary op) (descendExpr e)
    JsBinary op a b -> case descendExpr a, descendExpr b of
      Nothing, Nothing -> Nothing
      ma, mb -> Just (JsBinary op (fromMaybe a ma) (fromMaybe b mb))
    JsTernary c t el -> case descendExpr c, descendExpr t, descendExpr el of
      Nothing, Nothing, Nothing -> Nothing
      mc, mt, mel -> Just (JsTernary (fromMaybe c mc) (fromMaybe t mt) (fromMaybe el mel))
    JsAssign a b -> case descendExpr a, descendExpr b of
      Nothing, Nothing -> Nothing
      ma, mb -> Just (JsAssign (fromMaybe a ma) (fromMaybe b mb))
    JsSeq es -> map JsSeq (mapArrayOpt descendExpr es)
    JsPure e -> map JsPure (descendExpr e)
    JsComment l e -> map (JsComment l) (descendExpr e)
    _ -> Nothing

  descendArr = case _ of
    JsArrayVal e -> map JsArrayVal (descendExpr e)
    JsArraySpread e -> map JsArraySpread (descendExpr e)

  descendObj = case _ of
    JsObjProp k e -> map (JsObjProp k) (descendExpr e)
    JsObjSpread e -> map JsObjSpread (descendExpr e)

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
    JsLabeled l b -> JsLabeled l (descendBlock b)
    other -> other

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

-- | Sharing-preserving bottom-up expression rewrite across all statements and sub-expressions.
mapExprsBottomUpOpt :: (JsExpr -> Maybe JsExpr) -> Array JsStmt -> Maybe (Array JsStmt)
mapExprsBottomUpOpt f = mapArrayOpt goStmt
  where
  goStmt = case _ of
    JsConst bs -> map JsConst (mapNeaOpt (mapTupleSndOpt goExpr) bs)
    JsLet bs -> map JsLet (mapNeaOpt (mapTupleMaybeSndOpt goExpr) bs)
    JsExprStmt e -> map JsExprStmt (goExpr e)
    JsReturn mb -> map JsReturn (mapMaybeOpt goExpr mb)
    JsIf c t el -> case goExpr c, mapArrayOpt goStmt t, mapArrayOpt goStmt el of
      Nothing, Nothing, Nothing -> Nothing
      mc, mt, mel -> Just (JsIf (fromMaybe c mc) (fromMaybe t mt) (fromMaybe el mel))
    JsWhile c b -> case goExpr c, mapArrayOpt goStmt b of
      Nothing, Nothing -> Nothing
      mc, mb -> Just (JsWhile (fromMaybe c mc) (fromMaybe b mb))
    JsFor r ->
      let
        mi = goExpr r.initExpr
        me = mapMaybeOpt (mapTupleSndOpt goExpr) r.endIdent
        mc = goExpr r.cond
        ms = goExpr r.step
        mb = mapArrayOpt goStmt r.body
      in
        case mi, me, mc, ms, mb of
          Nothing, Nothing, Nothing, Nothing, Nothing -> Nothing
          _, _, _, _, _ ->
            Just
              ( JsFor r
                  { initExpr = fromMaybe r.initExpr mi
                  , endIdent = fromMaybe r.endIdent me
                  , cond = fromMaybe r.cond mc
                  , step = fromMaybe r.step ms
                  , body = fromMaybe r.body mb
                  }
              )
    JsForIn r -> case goExpr r.objExpr, mapArrayOpt goStmt r.body of
      Nothing, Nothing -> Nothing
      mo, mb -> Just (JsForIn r { objExpr = fromMaybe r.objExpr mo, body = fromMaybe r.body mb })
    JsLabeled l b -> map (JsLabeled l) (mapArrayOpt goStmt b)
    _ -> Nothing

  goExpr expr =
    let
      mInner = case expr of
        JsRuntimeCall h args -> map (JsRuntimeCall h) (mapArrayOpt goExpr args)
        JsArray elems -> map JsArray (mapArrayOpt goArr elems)
        JsObject elems -> map JsObject (mapArrayOpt goObj elems)
        JsProp e p -> map (\e' -> JsProp e' p) (goExpr e)
        JsIndex a b -> case goExpr a, goExpr b of
          Nothing, Nothing -> Nothing
          ma, mb -> Just (JsIndex (fromMaybe a ma) (fromMaybe b mb))
        JsCall fn args -> case goExpr fn, mapArrayOpt goArr args of
          Nothing, Nothing -> Nothing
          mfn, margs -> Just (JsCall (fromMaybe fn mfn) (fromMaybe args margs))
        JsNew fn args -> case goExpr fn, mapArrayOpt goArr args of
          Nothing, Nothing -> Nothing
          mfn, margs -> Just (JsNew (fromMaybe fn mfn) (fromMaybe args margs))
        JsArrow params body -> map (JsArrow params) (mapArrayOpt goStmt body)
        JsUnary op e -> map (JsUnary op) (goExpr e)
        JsBinary op a b -> case goExpr a, goExpr b of
          Nothing, Nothing -> Nothing
          ma, mb -> Just (JsBinary op (fromMaybe a ma) (fromMaybe b mb))
        JsTernary c t el -> case goExpr c, goExpr t, goExpr el of
          Nothing, Nothing, Nothing -> Nothing
          mc, mt, mel -> Just (JsTernary (fromMaybe c mc) (fromMaybe t mt) (fromMaybe el mel))
        JsAssign a b -> case goExpr a, goExpr b of
          Nothing, Nothing -> Nothing
          ma, mb -> Just (JsAssign (fromMaybe a ma) (fromMaybe b mb))
        JsSeq es -> map JsSeq (mapArrayOpt goExpr es)
        JsPure e -> map JsPure (goExpr e)
        JsComment l e -> map (JsComment l) (goExpr e)
        _ -> Nothing
    in
      case mInner of
        Nothing -> f expr
        Just inner' -> Just (fromMaybe inner' (f inner'))

  goArr = case _ of
    JsArrayVal e -> map JsArrayVal (goExpr e)
    JsArraySpread e -> map JsArraySpread (goExpr e)

  goObj = case _ of
    JsObjProp k e -> map (JsObjProp k) (goExpr e)
    JsObjSpread e -> map JsObjSpread (goExpr e)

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
    JsLabeled l b -> JsLabeled l (map goStmt b)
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
