-- | Sharing-preserving bottom-up AST traversal helpers re-exported by
-- | `Purjs.JsPass.AstUtil`. Returns `Nothing` with zero AST allocations
-- | whenever neither children nor the callback rewrite any node.
module Purjs.JsPass.AstUtil.WalkOpt
  ( mapArrayOpt
  , mapBlocksBottomUpOpt
  , mapBlocksBottomUpWithParamsOpt
  , mapExprsBottomUpOpt
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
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

mapPairOpt
  :: forall a b
   . (a -> Maybe a)
  -> (b -> Maybe b)
  -> Tuple a b
  -> Maybe (Tuple a b)
mapPairOpt fa fb (Tuple a b) = case fa a, fb b of
  Nothing, Nothing -> Nothing
  ma, mb -> Just (Tuple (fromMaybe a ma) (fromMaybe b mb))

-- | Sharing-preserving bottom-up block traversal: returns `Nothing` with zero
-- | AST allocations whenever neither children nor `f` modify any block.
mapBlocksBottomUpOpt
  :: Boolean -> (Array JsStmt -> Maybe (Array JsStmt)) -> Array JsStmt -> Maybe (Array JsStmt)
mapBlocksBottomUpOpt applyTopLevel f = mapBlocksBottomUpWithParamsOpt applyTopLevel (\_ -> f)

-- | Like `mapBlocksBottomUpOpt`, passing the enclosing `JsArrow` parameters
-- | (or `Set.empty` for control-flow blocks) to `f`.
mapBlocksBottomUpWithParamsOpt
  :: Boolean
  -> (Set JsIdent -> Array JsStmt -> Maybe (Array JsStmt))
  -> Array JsStmt
  -> Maybe (Array JsStmt)
mapBlocksBottomUpWithParamsOpt applyTopLevel f stmts =
  case mapArrayOpt (walkStmtOpt descendBlock descendExpr) stmts of
    Nothing -> if applyTopLevel then f Set.empty stmts else Nothing
    Just descended ->
      if applyTopLevel then Just (fromMaybe descended (f Set.empty descended))
      else Just descended
  where
  descendBlock scopeParams bs = case mapArrayOpt (walkStmtOpt descendBlock descendExpr) bs of
    Nothing -> f scopeParams bs
    Just bs' -> Just (fromMaybe bs' (f scopeParams bs'))

  descendExpr e = walkExprOpt descendBlock descendExpr e

-- | Sharing-preserving bottom-up expression rewrite across all statements and sub-expressions.
mapExprsBottomUpOpt :: (JsExpr -> Maybe JsExpr) -> Array JsStmt -> Maybe (Array JsStmt)
mapExprsBottomUpOpt f = mapArrayOpt goStmt
  where
  goBlock _ bs = mapArrayOpt goStmt bs
  goStmt s = walkStmtOpt goBlock goExpr s
  goExpr expr = case walkExprOpt goBlock goExpr expr of
    Nothing -> f expr
    Just inner' -> Just (fromMaybe inner' (f inner'))

walkStmtOpt
  :: (Set JsIdent -> Array JsStmt -> Maybe (Array JsStmt))
  -> (JsExpr -> Maybe JsExpr)
  -> JsStmt
  -> Maybe JsStmt
walkStmtOpt onBlock onExpr = case _ of
  JsConst bs -> map JsConst (mapNeaOpt (mapTupleSndOpt onExpr) bs)
  JsLet bs -> map JsLet (mapNeaOpt (mapTupleMaybeSndOpt onExpr) bs)
  JsExprStmt e -> map JsExprStmt (onExpr e)
  JsReturn mb -> map JsReturn (mapMaybeOpt onExpr mb)
  JsIf c t el -> case onExpr c, onBlock Set.empty t, onBlock Set.empty el of
    Nothing, Nothing, Nothing -> Nothing
    mc, mt, mel -> Just (JsIf (fromMaybe c mc) (fromMaybe t mt) (fromMaybe el mel))
  JsWhile c b -> case onExpr c, onBlock Set.empty b of
    Nothing, Nothing -> Nothing
    mc, mb -> Just (JsWhile (fromMaybe c mc) (fromMaybe b mb))
  JsFor r ->
    let
      mi = onExpr r.initExpr
      me = mapMaybeOpt (mapTupleSndOpt onExpr) r.endIdent
      mc = onExpr r.cond
      ms = onExpr r.step
      mb = onBlock Set.empty r.body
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
  JsForIn r -> case onExpr r.objExpr, onBlock Set.empty r.body of
    Nothing, Nothing -> Nothing
    mo, mb -> Just (JsForIn r { objExpr = fromMaybe r.objExpr mo, body = fromMaybe r.body mb })
  JsLabeled l b -> map (JsLabeled l) (onBlock Set.empty b)
  JsSwitch s cs d ->
    case onExpr s, mapArrayOpt (mapPairOpt onExpr (onBlock Set.empty)) cs, onBlock Set.empty d of
      Nothing, Nothing, Nothing -> Nothing
      ms, mcs, md -> Just (JsSwitch (fromMaybe s ms) (fromMaybe cs mcs) (fromMaybe d md))
  _ -> Nothing

walkExprOpt
  :: (Set JsIdent -> Array JsStmt -> Maybe (Array JsStmt))
  -> (JsExpr -> Maybe JsExpr)
  -> JsExpr
  -> Maybe JsExpr
walkExprOpt onBlock onExpr = case _ of
  JsRuntimeCall h args -> map (JsRuntimeCall h) (mapArrayOpt onExpr args)
  JsIntrinsic op args -> map (JsIntrinsic op) (mapArrayOpt onExpr args)
  JsArray elems -> map JsArray (mapArrayOpt onArr elems)
  JsObject elems -> map JsObject (mapArrayOpt onObj elems)
  JsProp e p -> map (\e' -> JsProp e' p) (onExpr e)
  JsIndex a b -> case onExpr a, onExpr b of
    Nothing, Nothing -> Nothing
    ma, mb -> Just (JsIndex (fromMaybe a ma) (fromMaybe b mb))
  JsCall fn args -> case onExpr fn, mapArrayOpt onArr args of
    Nothing, Nothing -> Nothing
    mfn, margs -> Just (JsCall (fromMaybe fn mfn) (fromMaybe args margs))
  JsNew fn args -> case onExpr fn, mapArrayOpt onArr args of
    Nothing, Nothing -> Nothing
    mfn, margs -> Just (JsNew (fromMaybe fn mfn) (fromMaybe args margs))
  JsArrow params body -> map (JsArrow params) (onBlock (Set.fromFoldable params) body)
  JsUnary op e -> map (JsUnary op) (onExpr e)
  JsBinary op a b -> case onExpr a, onExpr b of
    Nothing, Nothing -> Nothing
    ma, mb -> Just (JsBinary op (fromMaybe a ma) (fromMaybe b mb))
  JsTernary c t el -> case onExpr c, onExpr t, onExpr el of
    Nothing, Nothing, Nothing -> Nothing
    mc, mt, mel -> Just (JsTernary (fromMaybe c mc) (fromMaybe t mt) (fromMaybe el mel))
  JsAssign a b -> case onExpr a, onExpr b of
    Nothing, Nothing -> Nothing
    ma, mb -> Just (JsAssign (fromMaybe a ma) (fromMaybe b mb))
  JsSeq es -> map JsSeq (mapArrayOpt onExpr es)
  JsPure e -> map JsPure (onExpr e)
  JsComment l e -> map (JsComment l) (onExpr e)
  _ -> Nothing
  where
  onArr = case _ of
    JsArrayVal e -> map JsArrayVal (onExpr e)
    JsArraySpread e -> map JsArraySpread (onExpr e)

  onObj = case _ of
    JsObjProp k e -> map (JsObjProp k) (onExpr e)
    JsObjSpread e -> map JsObjSpread (onExpr e)
