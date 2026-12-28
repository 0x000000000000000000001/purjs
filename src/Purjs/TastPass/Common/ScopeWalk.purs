-- | Direct, zero-closure, short-circuiting traversals over `BackendSyntax` for
-- | `Purjs.TastPass.Common.Scope` and bounded AST size queries.
module Purjs.TastPass.Common.ScopeWalk
  ( anyBindsLevel
  , anyBindsLevelNea
  , anyInLevelSet
  , anyInLevelSetNea
  , countLevelCap
  , exprSizeCap
  , foldSyntax
  , freeLevelsDirect
  , mapArrayOpt
  , mapNeaOpt
  , mapSyntaxOpt
  , maxLevelDirect
  , stateArray
  , stateArrayOpt
  , stateNea
  , stateNeaOpt
  , stateSyntax
  , stateSyntaxOpt
  , syntaxAll
  , syntaxAny
  ) where

import Prelude

import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Newtype (unwrap)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.TastPass.Common.NeutralExpr (Binder)
import PureScript.Backend.Optimizer.CoreFn (Literal(..), Prop(..))
import PureScript.Backend.Optimizer.Semantics (NeutralExpr(..))
import PureScript.Backend.Optimizer.Syntax
  ( BackendEffect(..)
  , BackendOperator(..)
  , BackendSyntax(..)
  , Level
  , Pair(..)
  )

anyBindsLevel :: Level -> Array Binder -> Boolean
anyBindsLevel target bs = loop 0
  where
  loop i = case A.index bs i of
    Nothing -> false
    Just (Tuple _ l) -> l == target || loop (i + 1)

anyBindsLevelNea :: Level -> NEA.NonEmptyArray Binder -> Boolean
anyBindsLevelNea target = anyBindsLevel target <<< NEA.toArray

anyInLevelSet :: Set Level -> Array Binder -> Boolean
anyInLevelSet levels bs = loop 0
  where
  loop i = case A.index bs i of
    Nothing -> false
    Just (Tuple _ l) -> Set.member l levels || loop (i + 1)

anyInLevelSetNea :: Set Level -> NEA.NonEmptyArray Binder -> Boolean
anyInLevelSetNea levels = anyInLevelSet levels <<< NEA.toArray

countLevelCap :: Int -> Level -> NeutralExpr -> Int
countLevelCap cap target = countLevelGo cap target 0

countLevelGo :: Int -> Level -> Int -> NeutralExpr -> Int
countLevelGo cap target acc (NeutralExpr syntax)
  | acc >= cap = acc
  | otherwise = case syntax of
      Local _ l -> if l == target then acc + 1 else acc
      Var _ -> acc
      CtorDef _ _ _ _ -> acc
      PrimUndefined -> acc
      Fail _ -> acc
      Lit lit -> countLevelLit cap target acc lit
      App f xs -> countLevelNea cap target (countLevelGo cap target acc f) xs
      TypeApp e _ -> countLevelGo cap target acc e
      Typed _ e -> countLevelGo cap target acc e
      Abs ps b -> if anyBindsLevelNea target ps then acc else countLevelGo cap target acc b
      UncurriedAbs ps b -> if anyBindsLevel target ps then acc else countLevelGo cap target acc b
      UncurriedEffectAbs ps b ->
        if anyBindsLevel target ps then acc else countLevelGo cap target acc b
      UncurriedApp f xs -> countLevelArr cap target (countLevelGo cap target acc f) xs
      UncurriedEffectApp f xs -> countLevelArr cap target (countLevelGo cap target acc f) xs
      Accessor e _ -> countLevelGo cap target acc e
      Update e ps -> countLevelProps cap target (countLevelGo cap target acc e) ps
      CtorSaturated _ _ _ _ fs -> countLevelTupleArr cap target acc fs
      LetRec l bs b ->
        if l == target then acc
        else countLevelGo cap target (countLevelTupleNea cap target acc bs) b
      Let _ l v b -> countLevelBind cap target acc l v b
      EffectBind _ l v b -> countLevelBind cap target acc l v b
      EffectPure e -> countLevelGo cap target acc e
      EffectDefer e -> countLevelGo cap target acc e
      Branch ps d -> countLevelGo cap target (countLevelPairs cap target acc ps) d
      PrimOp op -> countLevelOp cap target acc op
      PrimEffect eff -> countLevelEff cap target acc eff

countLevelBind :: Int -> Level -> Int -> Level -> NeutralExpr -> NeutralExpr -> Int
countLevelBind cap target acc l v b =
  let
    acc1 = countLevelGo cap target acc v
  in
    if l == target || acc1 >= cap then acc1 else countLevelGo cap target acc1 b

countLevelLit :: Int -> Level -> Int -> Literal NeutralExpr -> Int
countLevelLit cap target acc = case _ of
  LitArray xs -> countLevelArr cap target acc xs
  LitRecord ps -> countLevelProps cap target acc ps
  _ -> acc

countLevelOp :: Int -> Level -> Int -> BackendOperator NeutralExpr -> Int
countLevelOp cap target acc = case _ of
  Op1 _ a -> countLevelGo cap target acc a
  Op2 _ a b -> countLevelGo cap target (countLevelGo cap target acc a) b

countLevelEff :: Int -> Level -> Int -> BackendEffect NeutralExpr -> Int
countLevelEff cap target acc = case _ of
  EffectRefNew a -> countLevelGo cap target acc a
  EffectRefRead a -> countLevelGo cap target acc a
  EffectRefWrite a b -> countLevelGo cap target (countLevelGo cap target acc a) b

countLevelArr :: Int -> Level -> Int -> Array NeutralExpr -> Int
countLevelArr cap target acc0 xs = loop 0 acc0
  where
  loop i acc
    | acc >= cap = acc
    | otherwise = case A.index xs i of
        Nothing -> acc
        Just x -> loop (i + 1) (countLevelGo cap target acc x)

countLevelNea :: Int -> Level -> Int -> NEA.NonEmptyArray NeutralExpr -> Int
countLevelNea cap target acc0 xs = loop 0 acc0
  where
  loop i acc
    | acc >= cap = acc
    | otherwise = case NEA.index xs i of
        Nothing -> acc
        Just x -> loop (i + 1) (countLevelGo cap target acc x)

countLevelProps :: Int -> Level -> Int -> Array (Prop NeutralExpr) -> Int
countLevelProps cap target acc0 ps = loop 0 acc0
  where
  loop i acc
    | acc >= cap = acc
    | otherwise = case A.index ps i of
        Nothing -> acc
        Just (Prop _ v) -> loop (i + 1) (countLevelGo cap target acc v)

countLevelTupleArr :: forall a. Int -> Level -> Int -> Array (Tuple a NeutralExpr) -> Int
countLevelTupleArr cap target acc0 fs = loop 0 acc0
  where
  loop i acc
    | acc >= cap = acc
    | otherwise = case A.index fs i of
        Nothing -> acc
        Just (Tuple _ v) -> loop (i + 1) (countLevelGo cap target acc v)

countLevelTupleNea
  :: forall a. Int -> Level -> Int -> NEA.NonEmptyArray (Tuple a NeutralExpr) -> Int
countLevelTupleNea cap target acc0 bs = loop 0 acc0
  where
  loop i acc
    | acc >= cap = acc
    | otherwise = case NEA.index bs i of
        Nothing -> acc
        Just (Tuple _ v) -> loop (i + 1) (countLevelGo cap target acc v)

countLevelPairs :: Int -> Level -> Int -> NEA.NonEmptyArray (Pair NeutralExpr) -> Int
countLevelPairs cap target acc0 ps = loop 0 acc0
  where
  loop i acc
    | acc >= cap = acc
    | otherwise = case NEA.index ps i of
        Nothing -> acc
        Just (Pair c b) ->
          loop (i + 1) (countLevelGo cap target (countLevelGo cap target acc c) b)

exprSizeCap :: Int -> NeutralExpr -> Int
exprSizeCap cap = exprSizeGo cap 0

exprSizeGo :: Int -> Int -> NeutralExpr -> Int
exprSizeGo cap acc (NeutralExpr syntax)
  | acc >= cap = acc
  | otherwise = case syntax of
      Typed _ e -> exprSizeGo cap acc e
      TypeApp e _ -> exprSizeGo cap acc e
      Var _ -> acc + 1
      Local _ _ -> acc + 1
      CtorDef _ _ _ _ -> acc + 1
      PrimUndefined -> acc + 1
      Fail _ -> acc + 1
      Lit lit -> exprSizeLit cap (acc + 1) lit
      App f xs -> exprSizeNea cap (exprSizeGo cap (acc + 1) f) xs
      Abs _ b -> exprSizeGo cap (acc + 1) b
      UncurriedAbs _ b -> exprSizeGo cap (acc + 1) b
      UncurriedEffectAbs _ b -> exprSizeGo cap (acc + 1) b
      UncurriedApp f xs -> exprSizeArr cap (exprSizeGo cap (acc + 1) f) xs
      UncurriedEffectApp f xs -> exprSizeArr cap (exprSizeGo cap (acc + 1) f) xs
      Accessor e _ -> exprSizeGo cap (acc + 1) e
      Update e ps -> exprSizeProps cap (exprSizeGo cap (acc + 1) e) ps
      CtorSaturated _ _ _ _ fs -> exprSizeTupleArr cap (acc + 1) fs
      LetRec _ bs b -> exprSizeGo cap (exprSizeTupleNea cap (acc + 1) bs) b
      Let _ _ v b -> exprSizeGo cap (exprSizeGo cap (acc + 1) v) b
      EffectBind _ _ v b -> exprSizeGo cap (exprSizeGo cap (acc + 1) v) b
      EffectPure e -> exprSizeGo cap (acc + 1) e
      EffectDefer e -> exprSizeGo cap (acc + 1) e
      Branch ps d -> exprSizeGo cap (exprSizePairs cap (acc + 1) ps) d
      PrimOp op -> case op of
        Op1 _ a -> exprSizeGo cap (acc + 1) a
        Op2 _ a b -> exprSizeGo cap (exprSizeGo cap (acc + 1) a) b
      PrimEffect eff -> case eff of
        EffectRefNew a -> exprSizeGo cap (acc + 1) a
        EffectRefRead a -> exprSizeGo cap (acc + 1) a
        EffectRefWrite a b -> exprSizeGo cap (exprSizeGo cap (acc + 1) a) b

exprSizeLit :: Int -> Int -> Literal NeutralExpr -> Int
exprSizeLit cap acc = case _ of
  LitArray xs -> exprSizeArr cap acc xs
  LitRecord ps -> exprSizeProps cap acc ps
  _ -> acc

exprSizeArr :: Int -> Int -> Array NeutralExpr -> Int
exprSizeArr cap acc0 xs = loop 0 acc0
  where
  loop i acc
    | acc >= cap = acc
    | otherwise = case A.index xs i of
        Nothing -> acc
        Just x -> loop (i + 1) (exprSizeGo cap acc x)

exprSizeNea :: Int -> Int -> NEA.NonEmptyArray NeutralExpr -> Int
exprSizeNea cap acc0 xs = loop 0 acc0
  where
  loop i acc
    | acc >= cap = acc
    | otherwise = case NEA.index xs i of
        Nothing -> acc
        Just x -> loop (i + 1) (exprSizeGo cap acc x)

exprSizeProps :: Int -> Int -> Array (Prop NeutralExpr) -> Int
exprSizeProps cap acc0 ps = loop 0 acc0
  where
  loop i acc
    | acc >= cap = acc
    | otherwise = case A.index ps i of
        Nothing -> acc
        Just (Prop _ v) -> loop (i + 1) (exprSizeGo cap acc v)

exprSizeTupleArr :: forall a. Int -> Int -> Array (Tuple a NeutralExpr) -> Int
exprSizeTupleArr cap acc0 fs = loop 0 acc0
  where
  loop i acc
    | acc >= cap = acc
    | otherwise = case A.index fs i of
        Nothing -> acc
        Just (Tuple _ v) -> loop (i + 1) (exprSizeGo cap acc v)

exprSizeTupleNea :: forall a. Int -> Int -> NEA.NonEmptyArray (Tuple a NeutralExpr) -> Int
exprSizeTupleNea cap acc0 bs = loop 0 acc0
  where
  loop i acc
    | acc >= cap = acc
    | otherwise = case NEA.index bs i of
        Nothing -> acc
        Just (Tuple _ v) -> loop (i + 1) (exprSizeGo cap acc v)

exprSizePairs :: Int -> Int -> NEA.NonEmptyArray (Pair NeutralExpr) -> Int
exprSizePairs cap acc0 ps = loop 0 acc0
  where
  loop i acc
    | acc >= cap = acc
    | otherwise = case NEA.index ps i of
        Nothing -> acc
        Just (Pair c b) -> loop (i + 1) (exprSizeGo cap (exprSizeGo cap acc c) b)

syntaxAll :: (NeutralExpr -> Boolean) -> BackendSyntax NeutralExpr -> Boolean
syntaxAll p = case _ of
  Var _ -> true
  Local _ _ -> true
  CtorDef _ _ _ _ -> true
  PrimUndefined -> true
  Fail _ -> true
  Lit lit -> case lit of
    LitArray xs -> A.all p xs
    LitRecord ps -> A.all (\(Prop _ v) -> p v) ps
    _ -> true
  App f xs -> p f && NEA.all p xs
  TypeApp e _ -> p e
  Typed _ e -> p e
  Abs _ b -> p b
  UncurriedAbs _ b -> p b
  UncurriedEffectAbs _ b -> p b
  UncurriedApp f xs -> p f && A.all p xs
  UncurriedEffectApp f xs -> p f && A.all p xs
  Accessor e _ -> p e
  Update e ps -> p e && A.all (\(Prop _ v) -> p v) ps
  CtorSaturated _ _ _ _ fs -> A.all (\(Tuple _ v) -> p v) fs
  LetRec _ bs b -> NEA.all (\(Tuple _ v) -> p v) bs && p b
  Let _ _ v b -> p v && p b
  EffectBind _ _ v b -> p v && p b
  EffectPure e -> p e
  EffectDefer e -> p e
  Branch ps d -> NEA.all (\(Pair c b) -> p c && p b) ps && p d
  PrimOp op -> case op of
    Op1 _ a -> p a
    Op2 _ a b -> p a && p b
  PrimEffect eff -> case eff of
    EffectRefNew a -> p a
    EffectRefRead a -> p a
    EffectRefWrite a b -> p a && p b

syntaxAny :: (NeutralExpr -> Boolean) -> BackendSyntax NeutralExpr -> Boolean
syntaxAny p = case _ of
  Var _ -> false
  Local _ _ -> false
  CtorDef _ _ _ _ -> false
  PrimUndefined -> false
  Fail _ -> false
  Lit lit -> case lit of
    LitArray xs -> A.any p xs
    LitRecord ps -> A.any (\(Prop _ v) -> p v) ps
    _ -> false
  App f xs -> p f || NEA.any p xs
  TypeApp e _ -> p e
  Typed _ e -> p e
  Abs _ b -> p b
  UncurriedAbs _ b -> p b
  UncurriedEffectAbs _ b -> p b
  UncurriedApp f xs -> p f || A.any p xs
  UncurriedEffectApp f xs -> p f || A.any p xs
  Accessor e _ -> p e
  Update e ps -> p e || A.any (\(Prop _ v) -> p v) ps
  CtorSaturated _ _ _ _ fs -> A.any (\(Tuple _ v) -> p v) fs
  LetRec _ bs b -> NEA.any (\(Tuple _ v) -> p v) bs || p b
  Let _ _ v b -> p v || p b
  EffectBind _ _ v b -> p v || p b
  EffectPure e -> p e
  EffectDefer e -> p e
  Branch ps d -> NEA.any (\(Pair c b) -> p c || p b) ps || p d
  PrimOp op -> case op of
    Op1 _ a -> p a
    Op2 _ a b -> p a || p b
  PrimEffect eff -> case eff of
    EffectRefNew a -> p a
    EffectRefRead a -> p a
    EffectRefWrite a b -> p a || p b

foldSyntax :: forall a. (a -> NeutralExpr -> a) -> a -> BackendSyntax NeutralExpr -> a
foldSyntax step init = case _ of
  Var _ -> init
  Local _ _ -> init
  CtorDef _ _ _ _ -> init
  PrimUndefined -> init
  Fail _ -> init
  Lit lit -> case lit of
    LitArray xs -> foldl step init xs
    LitRecord ps -> foldl (\a (Prop _ v) -> step a v) init ps
    _ -> init
  App f xs -> foldl step (step init f) (NEA.toArray xs)
  TypeApp e _ -> step init e
  Typed _ e -> step init e
  Abs _ b -> step init b
  UncurriedAbs _ b -> step init b
  UncurriedEffectAbs _ b -> step init b
  UncurriedApp f xs -> foldl step (step init f) xs
  UncurriedEffectApp f xs -> foldl step (step init f) xs
  Accessor e _ -> step init e
  Update e ps -> foldl (\a (Prop _ v) -> step a v) (step init e) ps
  CtorSaturated _ _ _ _ fs -> foldl (\a (Tuple _ v) -> step a v) init fs
  LetRec _ bs b -> step (foldl (\a (Tuple _ v) -> step a v) init (NEA.toArray bs)) b
  Let _ _ v b -> step (step init v) b
  EffectBind _ _ v b -> step (step init v) b
  EffectPure e -> step init e
  EffectDefer e -> step init e
  Branch ps d -> step (foldl (\a (Pair c b) -> step (step a c) b) init (NEA.toArray ps)) d
  PrimOp op -> case op of
    Op1 _ a -> step init a
    Op2 _ a b -> step (step init a) b
  PrimEffect eff -> case eff of
    EffectRefNew a -> step init a
    EffectRefRead a -> step init a
    EffectRefWrite a b -> step (step init a) b

maxLevelDirect :: NeutralExpr -> Int
maxLevelDirect expr = maxLevelGo 0 expr

maxLevelGo :: Int -> NeutralExpr -> Int
maxLevelGo m (NeutralExpr syntax) = case syntax of
  Local _ l -> max m (unwrap l)
  Var _ -> m
  CtorDef _ _ _ _ -> m
  PrimUndefined -> m
  Fail _ -> m
  Let _ l val body -> maxLevelGo (maxLevelGo (max m (unwrap l)) val) body
  EffectBind _ l val body -> maxLevelGo (maxLevelGo (max m (unwrap l)) val) body
  Abs params body ->
    maxLevelGo (foldl (\acc (Tuple _ l) -> max acc (unwrap l)) m (NEA.toArray params)) body
  UncurriedAbs params body ->
    maxLevelGo (foldl (\acc (Tuple _ l) -> max acc (unwrap l)) m params) body
  UncurriedEffectAbs params body ->
    maxLevelGo (foldl (\acc (Tuple _ l) -> max acc (unwrap l)) m params) body
  LetRec l binds body ->
    let
      m1 = foldl (\acc (Tuple _ v) -> maxLevelGo acc v) (max m (unwrap l)) (NEA.toArray binds)
    in
      maxLevelGo m1 body
  other -> foldSyntax maxLevelGo m other

freeLevelsDirect :: NeutralExpr -> Set Level
freeLevelsDirect expr = addFreeLevels Set.empty Set.empty expr

addFreeLevels :: Set Level -> Set Level -> NeutralExpr -> Set Level
addFreeLevels bound acc (NeutralExpr syntax) = case syntax of
  Local _ l ->
    if Set.member l bound || Set.member l acc then acc else Set.insert l acc
  Var _ -> acc
  CtorDef _ _ _ _ -> acc
  PrimUndefined -> acc
  Fail _ -> acc
  Let _ l val body ->
    addFreeLevels (Set.insert l bound) (addFreeLevels bound acc val) body
  EffectBind _ l val body ->
    addFreeLevels (Set.insert l bound) (addFreeLevels bound acc val) body
  Abs params body ->
    let
      bound' = foldl (\s (Tuple _ l) -> Set.insert l s) bound (NEA.toArray params)
    in
      addFreeLevels bound' acc body
  UncurriedAbs params body ->
    let
      bound' = foldl (\s (Tuple _ l) -> Set.insert l s) bound params
    in
      addFreeLevels bound' acc body
  UncurriedEffectAbs params body ->
    let
      bound' = foldl (\s (Tuple _ l) -> Set.insert l s) bound params
    in
      addFreeLevels bound' acc body
  LetRec l binds body ->
    let
      bound' = Set.insert l bound
      acc1 = foldl (\a (Tuple _ v) -> addFreeLevels bound' a v) acc (NEA.toArray binds)
    in
      addFreeLevels bound' acc1 body
  other -> foldSyntax (addFreeLevels bound) acc other

mapArrayOpt :: forall a. (a -> Maybe a) -> Array a -> Maybe (Array a)
mapArrayOpt f xs = case xs of
  [] -> Nothing
  [ a ] -> case f a of
    Nothing -> Nothing
    Just a' -> Just [ a' ]
  [ a, b ] -> case f a, f b of
    Nothing, Nothing -> Nothing
    ma, mb -> Just [ fromMaybe a ma, fromMaybe b mb ]
  _ -> scan 0
  where
  len = A.length xs
  scan i
    | i >= len = Nothing
    | otherwise = case A.index xs i of
        Nothing -> Nothing
        Just x -> case f x of
          Nothing -> scan (i + 1)
          Just x' -> Just (build (i + 1) (A.snoc (A.slice 0 i xs) x'))
  build i acc
    | i >= len = acc
    | otherwise = case A.index xs i of
        Nothing -> acc
        Just x -> build (i + 1) (A.snoc acc (fromMaybe x (f x)))

mapNeaOpt :: forall a. (a -> Maybe a) -> NEA.NonEmptyArray a -> Maybe (NEA.NonEmptyArray a)
mapNeaOpt f xs = case mapArrayOpt f (NEA.toArray xs) of
  Nothing -> Nothing
  Just arr -> NEA.fromArray arr

mapPropOpt :: (NeutralExpr -> Maybe NeutralExpr) -> Prop NeutralExpr -> Maybe (Prop NeutralExpr)
mapPropOpt f (Prop k v) = case f v of
  Nothing -> Nothing
  Just v' -> Just (Prop k v')

mapTupleSndOpt
  :: forall a
   . (NeutralExpr -> Maybe NeutralExpr)
  -> Tuple a NeutralExpr
  -> Maybe (Tuple a NeutralExpr)
mapTupleSndOpt f (Tuple k v) = case f v of
  Nothing -> Nothing
  Just v' -> Just (Tuple k v')

mapPairOpt :: (NeutralExpr -> Maybe NeutralExpr) -> Pair NeutralExpr -> Maybe (Pair NeutralExpr)
mapPairOpt f (Pair c b) = case f c, f b of
  Nothing, Nothing -> Nothing
  mc, mb -> Just (Pair (fromMaybe c mc) (fromMaybe b mb))

mapSyntaxOpt
  :: (NeutralExpr -> Maybe NeutralExpr)
  -> BackendSyntax NeutralExpr
  -> Maybe (BackendSyntax NeutralExpr)
mapSyntaxOpt f syntax = case syntax of
  Var _ -> Nothing
  Local _ _ -> Nothing
  CtorDef _ _ _ _ -> Nothing
  PrimUndefined -> Nothing
  Fail _ -> Nothing
  Lit lit -> case lit of
    LitArray xs -> case mapArrayOpt f xs of
      Nothing -> Nothing
      Just xs' -> Just (Lit (LitArray xs'))
    LitRecord ps -> case mapArrayOpt (mapPropOpt f) ps of
      Nothing -> Nothing
      Just ps' -> Just (Lit (LitRecord ps'))
    _ -> Nothing
  App fn args -> case f fn, mapNeaOpt f args of
    Nothing, Nothing -> Nothing
    mfn, margs -> Just (App (fromMaybe fn mfn) (fromMaybe args margs))
  TypeApp e ty -> case f e of
    Nothing -> Nothing
    Just e' -> Just (TypeApp e' ty)
  Typed ty e -> case f e of
    Nothing -> Nothing
    Just e' -> Just (Typed ty e')
  Abs ps b -> case f b of
    Nothing -> Nothing
    Just b' -> Just (Abs ps b')
  UncurriedAbs ps b -> case f b of
    Nothing -> Nothing
    Just b' -> Just (UncurriedAbs ps b')
  UncurriedEffectAbs ps b -> case f b of
    Nothing -> Nothing
    Just b' -> Just (UncurriedEffectAbs ps b')
  UncurriedApp fn args -> case f fn, mapArrayOpt f args of
    Nothing, Nothing -> Nothing
    mfn, margs -> Just (UncurriedApp (fromMaybe fn mfn) (fromMaybe args margs))
  UncurriedEffectApp fn args -> case f fn, mapArrayOpt f args of
    Nothing, Nothing -> Nothing
    mfn, margs -> Just (UncurriedEffectApp (fromMaybe fn mfn) (fromMaybe args margs))
  Accessor e acc -> case f e of
    Nothing -> Nothing
    Just e' -> Just (Accessor e' acc)
  Update e ps -> case f e, mapArrayOpt (mapPropOpt f) ps of
    Nothing, Nothing -> Nothing
    me, mps -> Just (Update (fromMaybe e me) (fromMaybe ps mps))
  CtorSaturated q ct ty ci fs -> case mapArrayOpt (mapTupleSndOpt f) fs of
    Nothing -> Nothing
    Just fs' -> Just (CtorSaturated q ct ty ci fs')
  LetRec l bs b -> case mapNeaOpt (mapTupleSndOpt f) bs, f b of
    Nothing, Nothing -> Nothing
    mbs, mb -> Just (LetRec l (fromMaybe bs mbs) (fromMaybe b mb))
  Let id l v b -> case f v, f b of
    Nothing, Nothing -> Nothing
    mv, mb -> Just (Let id l (fromMaybe v mv) (fromMaybe b mb))
  EffectBind id l v b -> case f v, f b of
    Nothing, Nothing -> Nothing
    mv, mb -> Just (EffectBind id l (fromMaybe v mv) (fromMaybe b mb))
  EffectPure e -> case f e of
    Nothing -> Nothing
    Just e' -> Just (EffectPure e')
  EffectDefer e -> case f e of
    Nothing -> Nothing
    Just e' -> Just (EffectDefer e')
  Branch ps d -> case mapNeaOpt (mapPairOpt f) ps, f d of
    Nothing, Nothing -> Nothing
    mps, md -> Just (Branch (fromMaybe ps mps) (fromMaybe d md))
  PrimOp op -> case op of
    Op1 o a -> case f a of
      Nothing -> Nothing
      Just a' -> Just (PrimOp (Op1 o a'))
    Op2 o a b -> case f a, f b of
      Nothing, Nothing -> Nothing
      ma, mb -> Just (PrimOp (Op2 o (fromMaybe a ma) (fromMaybe b mb)))
  PrimEffect eff -> case eff of
    EffectRefNew a -> case f a of
      Nothing -> Nothing
      Just a' -> Just (PrimEffect (EffectRefNew a'))
    EffectRefRead a -> case f a of
      Nothing -> Nothing
      Just a' -> Just (PrimEffect (EffectRefRead a'))
    EffectRefWrite a b -> case f a, f b of
      Nothing, Nothing -> Nothing
      ma, mb -> Just (PrimEffect (EffectRefWrite (fromMaybe a ma) (fromMaybe b mb)))

stateArrayOpt
  :: forall s a
   . (s -> a -> Maybe (Tuple s a))
  -> s
  -> Array a
  -> Maybe (Tuple s (Array a))
stateArrayOpt f s0 xs = case xs of
  [] -> Nothing
  [ a ] -> case f s0 a of
    Nothing -> Nothing
    Just (Tuple s1 a') -> Just (Tuple s1 [ a' ])
  [ a, b ] -> case f s0 a of
    Nothing -> case f s0 b of
      Nothing -> Nothing
      Just (Tuple s1 b') -> Just (Tuple s1 [ a, b' ])
    Just (Tuple s1 a') -> case f s1 b of
      Nothing -> Just (Tuple s1 [ a', b ])
      Just (Tuple s2 b') -> Just (Tuple s2 [ a', b' ])
  _ -> scan 0
  where
  len = A.length xs
  scan i
    | i >= len = Nothing
    | otherwise = case A.index xs i of
        Nothing -> Nothing
        Just x -> case f s0 x of
          Nothing -> scan (i + 1)
          Just (Tuple s1 x') -> Just (build (i + 1) s1 (A.snoc (A.slice 0 i xs) x'))
  build i s acc
    | i >= len = Tuple s acc
    | otherwise = case A.index xs i of
        Nothing -> Tuple s acc
        Just x -> case f s x of
          Nothing -> build (i + 1) s (A.snoc acc x)
          Just (Tuple s' x') -> build (i + 1) s' (A.snoc acc x')

stateNeaOpt
  :: forall s a
   . (s -> a -> Maybe (Tuple s a))
  -> s
  -> NEA.NonEmptyArray a
  -> Maybe (Tuple s (NEA.NonEmptyArray a))
stateNeaOpt f s0 xs = case stateArrayOpt f s0 (NEA.toArray xs) of
  Nothing -> Nothing
  Just (Tuple s1 arr) -> case NEA.fromArray arr of
    Just ne -> Just (Tuple s1 ne)
    Nothing -> Nothing

statePropOpt
  :: forall s
   . (s -> NeutralExpr -> Maybe (Tuple s NeutralExpr))
  -> s
  -> Prop NeutralExpr
  -> Maybe (Tuple s (Prop NeutralExpr))
statePropOpt f s (Prop k v) = case f s v of
  Nothing -> Nothing
  Just (Tuple s' v') -> Just (Tuple s' (Prop k v'))

stateTupleSndOpt
  :: forall s a
   . (s -> NeutralExpr -> Maybe (Tuple s NeutralExpr))
  -> s
  -> Tuple a NeutralExpr
  -> Maybe (Tuple s (Tuple a NeutralExpr))
stateTupleSndOpt f s (Tuple k v) = case f s v of
  Nothing -> Nothing
  Just (Tuple s' v') -> Just (Tuple s' (Tuple k v'))

statePairOpt
  :: forall s
   . (s -> NeutralExpr -> Maybe (Tuple s NeutralExpr))
  -> s
  -> Pair NeutralExpr
  -> Maybe (Tuple s (Pair NeutralExpr))
statePairOpt f s0 (Pair c b) = case f s0 c of
  Nothing -> case f s0 b of
    Nothing -> Nothing
    Just (Tuple s1 b') -> Just (Tuple s1 (Pair c b'))
  Just (Tuple s1 c') -> case f s1 b of
    Nothing -> Just (Tuple s1 (Pair c' b))
    Just (Tuple s2 b') -> Just (Tuple s2 (Pair c' b'))

statePair2Opt
  :: forall s a b r
   . (s -> a -> Maybe (Tuple s a))
  -> (s -> b -> Maybe (Tuple s b))
  -> (a -> b -> r)
  -> s
  -> a
  -> b
  -> Maybe (Tuple s r)
statePair2Opt fa fb mk s0 a b = case fa s0 a of
  Nothing -> case fb s0 b of
    Nothing -> Nothing
    Just (Tuple s1 b') -> Just (Tuple s1 (mk a b'))
  Just (Tuple s1 a') -> case fb s1 b of
    Nothing -> Just (Tuple s1 (mk a' b))
    Just (Tuple s2 b') -> Just (Tuple s2 (mk a' b'))

stateSyntaxOpt
  :: forall s
   . (s -> NeutralExpr -> Maybe (Tuple s NeutralExpr))
  -> s
  -> BackendSyntax NeutralExpr
  -> Maybe (Tuple s (BackendSyntax NeutralExpr))
stateSyntaxOpt f s0 syntax = case syntax of
  Var _ -> Nothing
  Local _ _ -> Nothing
  CtorDef _ _ _ _ -> Nothing
  PrimUndefined -> Nothing
  Fail _ -> Nothing
  Lit lit -> case lit of
    LitArray xs -> case stateArrayOpt f s0 xs of
      Nothing -> Nothing
      Just (Tuple s1 xs') -> Just (Tuple s1 (Lit (LitArray xs')))
    LitRecord ps -> case stateArrayOpt (statePropOpt f) s0 ps of
      Nothing -> Nothing
      Just (Tuple s1 ps') -> Just (Tuple s1 (Lit (LitRecord ps')))
    _ -> Nothing
  App fn args -> statePair2Opt f (stateNeaOpt f) App s0 fn args
  TypeApp e ty -> case f s0 e of
    Nothing -> Nothing
    Just (Tuple s1 e') -> Just (Tuple s1 (TypeApp e' ty))
  Typed ty e -> case f s0 e of
    Nothing -> Nothing
    Just (Tuple s1 e') -> Just (Tuple s1 (Typed ty e'))
  Abs ps b -> case f s0 b of
    Nothing -> Nothing
    Just (Tuple s1 b') -> Just (Tuple s1 (Abs ps b'))
  UncurriedAbs ps b -> case f s0 b of
    Nothing -> Nothing
    Just (Tuple s1 b') -> Just (Tuple s1 (UncurriedAbs ps b'))
  UncurriedEffectAbs ps b -> case f s0 b of
    Nothing -> Nothing
    Just (Tuple s1 b') -> Just (Tuple s1 (UncurriedEffectAbs ps b'))
  UncurriedApp fn args -> statePair2Opt f (stateArrayOpt f) UncurriedApp s0 fn args
  UncurriedEffectApp fn args -> statePair2Opt f (stateArrayOpt f) UncurriedEffectApp s0 fn args
  Accessor e acc -> case f s0 e of
    Nothing -> Nothing
    Just (Tuple s1 e') -> Just (Tuple s1 (Accessor e' acc))
  Update e ps -> statePair2Opt f (stateArrayOpt (statePropOpt f)) Update s0 e ps
  CtorSaturated q ct ty ci fs -> case stateArrayOpt (stateTupleSndOpt f) s0 fs of
    Nothing -> Nothing
    Just (Tuple s1 fs') -> Just (Tuple s1 (CtorSaturated q ct ty ci fs'))
  LetRec l bs b -> statePair2Opt (stateNeaOpt (stateTupleSndOpt f)) f (LetRec l) s0 bs b
  Let id l v b -> statePair2Opt f f (Let id l) s0 v b
  EffectBind id l v b -> statePair2Opt f f (EffectBind id l) s0 v b
  EffectPure e -> case f s0 e of
    Nothing -> Nothing
    Just (Tuple s1 e') -> Just (Tuple s1 (EffectPure e'))
  EffectDefer e -> case f s0 e of
    Nothing -> Nothing
    Just (Tuple s1 e') -> Just (Tuple s1 (EffectDefer e'))
  Branch ps d -> statePair2Opt (stateNeaOpt (statePairOpt f)) f Branch s0 ps d
  PrimOp op -> case op of
    Op1 o a -> case f s0 a of
      Nothing -> Nothing
      Just (Tuple s1 a') -> Just (Tuple s1 (PrimOp (Op1 o a')))
    Op2 o a b -> statePair2Opt f f (\a' b' -> PrimOp (Op2 o a' b')) s0 a b
  PrimEffect eff -> case eff of
    EffectRefNew a -> case f s0 a of
      Nothing -> Nothing
      Just (Tuple s1 a') -> Just (Tuple s1 (PrimEffect (EffectRefNew a')))
    EffectRefRead a -> case f s0 a of
      Nothing -> Nothing
      Just (Tuple s1 a') -> Just (Tuple s1 (PrimEffect (EffectRefRead a')))
    EffectRefWrite a b -> statePair2Opt f f (\a' b' -> PrimEffect (EffectRefWrite a' b')) s0 a b

stateArray :: forall s a b. (s -> a -> Tuple s b) -> s -> Array a -> Tuple s (Array b)
stateArray f s0 xs = case xs of
  [] -> Tuple s0 []
  [ a ] ->
    let
      Tuple s1 a' = f s0 a
    in
      Tuple s1 [ a' ]
  _ -> go 0 s0 []
  where
  len = A.length xs
  go i s acc
    | i >= len = Tuple s acc
    | otherwise = case A.index xs i of
        Nothing -> Tuple s acc
        Just x ->
          let
            Tuple s' x' = f s x
          in
            go (i + 1) s' (A.snoc acc x')

stateNea
  :: forall s a b
   . (s -> a -> Tuple s b)
  -> s
  -> NEA.NonEmptyArray a
  -> Tuple s (NEA.NonEmptyArray b)
stateNea f s0 xs =
  let
    Tuple s1 h' = f s0 (NEA.head xs)
    Tuple s2 t' = stateArray f s1 (NEA.tail xs)
  in
    Tuple s2 (NEA.cons' h' t')

stateSyntax
  :: forall s
   . (s -> NeutralExpr -> Tuple s NeutralExpr)
  -> s
  -> BackendSyntax NeutralExpr
  -> Tuple s (BackendSyntax NeutralExpr)
stateSyntax f s0 syntax = case syntax of
  Var _ -> Tuple s0 syntax
  Local _ _ -> Tuple s0 syntax
  CtorDef _ _ _ _ -> Tuple s0 syntax
  PrimUndefined -> Tuple s0 syntax
  Fail _ -> Tuple s0 syntax
  Lit lit -> case lit of
    LitArray xs ->
      let
        Tuple s1 xs' = stateArray f s0 xs
      in
        Tuple s1 (Lit (LitArray xs'))
    LitRecord ps ->
      let
        Tuple s1 ps' = stateArray (\s (Prop k v) -> let Tuple s' v' = f s v in Tuple s' (Prop k v'))
          s0
          ps
      in
        Tuple s1 (Lit (LitRecord ps'))
    _ -> Tuple s0 syntax
  App fn args ->
    let
      Tuple s1 fn' = f s0 fn
      Tuple s2 args' = stateNea f s1 args
    in
      Tuple s2 (App fn' args')
  TypeApp e ty ->
    let
      Tuple s1 e' = f s0 e
    in
      Tuple s1 (TypeApp e' ty)
  Typed ty e ->
    let
      Tuple s1 e' = f s0 e
    in
      Tuple s1 (Typed ty e')
  Abs ps b ->
    let
      Tuple s1 b' = f s0 b
    in
      Tuple s1 (Abs ps b')
  UncurriedAbs ps b ->
    let
      Tuple s1 b' = f s0 b
    in
      Tuple s1 (UncurriedAbs ps b')
  UncurriedEffectAbs ps b ->
    let
      Tuple s1 b' = f s0 b
    in
      Tuple s1 (UncurriedEffectAbs ps b')
  UncurriedApp fn args ->
    let
      Tuple s1 fn' = f s0 fn
      Tuple s2 args' = stateArray f s1 args
    in
      Tuple s2 (UncurriedApp fn' args')
  UncurriedEffectApp fn args ->
    let
      Tuple s1 fn' = f s0 fn
      Tuple s2 args' = stateArray f s1 args
    in
      Tuple s2 (UncurriedEffectApp fn' args')
  Accessor e acc ->
    let
      Tuple s1 e' = f s0 e
    in
      Tuple s1 (Accessor e' acc)
  Update e ps ->
    let
      Tuple s1 e' = f s0 e
      Tuple s2 ps' = stateArray (\s (Prop k v) -> let Tuple s' v' = f s v in Tuple s' (Prop k v'))
        s1
        ps
    in
      Tuple s2 (Update e' ps')
  CtorSaturated q ct ty ci fs ->
    let
      Tuple s1 fs' = stateArray (\s (Tuple k v) -> let Tuple s' v' = f s v in Tuple s' (Tuple k v'))
        s0
        fs
    in
      Tuple s1 (CtorSaturated q ct ty ci fs')
  LetRec l bs b ->
    let
      Tuple s1 bs' = stateNea (\s (Tuple k v) -> let Tuple s' v' = f s v in Tuple s' (Tuple k v'))
        s0
        bs
      Tuple s2 b' = f s1 b
    in
      Tuple s2 (LetRec l bs' b')
  Let id l v b ->
    let
      Tuple s1 v' = f s0 v
      Tuple s2 b' = f s1 b
    in
      Tuple s2 (Let id l v' b')
  EffectBind id l v b ->
    let
      Tuple s1 v' = f s0 v
      Tuple s2 b' = f s1 b
    in
      Tuple s2 (EffectBind id l v' b')
  EffectPure e ->
    let
      Tuple s1 e' = f s0 e
    in
      Tuple s1 (EffectPure e')
  EffectDefer e ->
    let
      Tuple s1 e' = f s0 e
    in
      Tuple s1 (EffectDefer e')
  Branch ps d ->
    let
      Tuple s1 ps' = stateNea
        ( \s (Pair c b) ->
            let
              Tuple s' c' = f s c
              Tuple s'' b' = f s' b
            in
              Tuple s'' (Pair c' b')
        )
        s0
        ps
      Tuple s2 d' = f s1 d
    in
      Tuple s2 (Branch ps' d')
  PrimOp op -> case op of
    Op1 o a ->
      let
        Tuple s1 a' = f s0 a
      in
        Tuple s1 (PrimOp (Op1 o a'))
    Op2 o a b ->
      let
        Tuple s1 a' = f s0 a
        Tuple s2 b' = f s1 b
      in
        Tuple s2 (PrimOp (Op2 o a' b'))
  PrimEffect eff -> case eff of
    EffectRefNew a ->
      let
        Tuple s1 a' = f s0 a
      in
        Tuple s1 (PrimEffect (EffectRefNew a'))
    EffectRefRead a ->
      let
        Tuple s1 a' = f s0 a
      in
        Tuple s1 (PrimEffect (EffectRefRead a'))
    EffectRefWrite a b ->
      let
        Tuple s1 a' = f s0 a
        Tuple s2 b' = f s1 b
      in
        Tuple s2 (PrimEffect (EffectRefWrite a' b'))
