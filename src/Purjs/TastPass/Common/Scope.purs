-- | Shared lexical scope queries, capture-avoiding traversals, substitutions,
-- | and local-availability descents across Purjs.TastPass.
module Purjs.TastPass.Common.Scope
  ( module ReExports
  , allNonShadowed
  , allNonShadowedTracking
  , anyNonShadowed
  , anyNonShadowedTracking
  , bindsLevel
  , countLevel
  , descendLocals
  , foldNonShadowed
  , freeLevels
  , hasFreeLevel
  , mapNonShadowed
  , mapNonShadowedOpt
  , maxBinderLevel
  , maxLevel
  , renameLevel
  , renameLevelWithIdent
  , replaceLevelWithExpr
  , stateNonShadowedOpt
  , traverseNonShadowed
  ) where

import Prelude

import Data.Array.NonEmpty as NEA
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Newtype (unwrap)
import Data.Set (Set)
import Data.Set as Set
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Purjs.TastPass.Common.NeutralExpr (Binder)
import Purjs.TastPass.Common.ScopeWalk
  ( anyBindsLevel
  , countLevelCap
  , exprSizeCap
  ) as ReExports
import Purjs.TastPass.Common.ScopeWalk
  ( anyBindsLevel
  , anyBindsLevelNea
  , anyInLevelSet
  , anyInLevelSetNea
  , countLevelCap
  , foldSyntax
  , freeLevelsDirect
  , mapSyntaxOpt
  , maxLevelDirect
  , stateNeaOpt
  , stateSyntaxOpt
  , syntaxAll
  , syntaxAny
  )
import PureScript.Backend.Optimizer.CoreFn (Ident)
import PureScript.Backend.Optimizer.Semantics (NeutralExpr(..))
import PureScript.Backend.Optimizer.Syntax (BackendSyntax(..), Level)

maxBinderLevel :: Array Binder -> Int
maxBinderLevel bs = foldl (\m (Tuple _ l) -> max m (unwrap l)) 0 bs

maxLevel :: NeutralExpr -> Int
maxLevel expr = maxLevelDirect expr

foldNonShadowed
  :: forall a
   . Level
  -> (a -> NeutralExpr -> a)
  -> a
  -> BackendSyntax NeutralExpr
  -> a
foldNonShadowed target step init = case _ of
  Let _ l val body ->
    let
      acc1 = step init val
    in
      if l == target then acc1 else step acc1 body
  EffectBind _ l val body ->
    let
      acc1 = step init val
    in
      if l == target then acc1 else step acc1 body
  Abs params body ->
    if anyBindsLevelNea target params then init else step init body
  UncurriedAbs params body ->
    if anyBindsLevel target params then init else step init body
  UncurriedEffectAbs params body ->
    if anyBindsLevel target params then init else step init body
  LetRec l binds body ->
    if l == target then init
    else step (foldl (\acc (Tuple _ v) -> step acc v) init binds) body
  other -> foldSyntax step init other

allNonShadowed :: Level -> (NeutralExpr -> Boolean) -> BackendSyntax NeutralExpr -> Boolean
allNonShadowed target check = case _ of
  Let _ l val body -> check val && (l == target || check body)
  EffectBind _ l val body -> check val && (l == target || check body)
  Abs params body -> anyBindsLevelNea target params || check body
  UncurriedAbs params body -> anyBindsLevel target params || check body
  UncurriedEffectAbs params body -> anyBindsLevel target params || check body
  LetRec l binds body ->
    l == target || (NEA.all (\(Tuple _ v) -> check v) binds && check body)
  other -> syntaxAll check other

anyNonShadowed :: Level -> (NeutralExpr -> Boolean) -> BackendSyntax NeutralExpr -> Boolean
anyNonShadowed target check = case _ of
  Let _ l val body -> check val || (l /= target && check body)
  EffectBind _ l val body -> check val || (l /= target && check body)
  Abs params body -> not (anyBindsLevelNea target params) && check body
  UncurriedAbs params body -> not (anyBindsLevel target params) && check body
  UncurriedEffectAbs params body -> not (anyBindsLevel target params) && check body
  LetRec l binds body ->
    l /= target && (NEA.any (\(Tuple _ v) -> check v) binds || check body)
  other -> syntaxAny check other

allNonShadowedTracking
  :: Level
  -> Set Level
  -> Boolean
  -> (Boolean -> NeutralExpr -> Boolean)
  -> BackendSyntax NeutralExpr
  -> Boolean
allNonShadowedTracking target tracked shadowed check = case _ of
  Let _ l val body ->
    check shadowed val && (l == target || check (shadowed || Set.member l tracked) body)
  EffectBind _ l val body ->
    check shadowed val && (l == target || check (shadowed || Set.member l tracked) body)
  Abs params body ->
    anyBindsLevelNea target params || check (shadowed || anyInLevelSetNea tracked params) body
  UncurriedAbs params body ->
    anyBindsLevel target params || check (shadowed || anyInLevelSet tracked params) body
  UncurriedEffectAbs params body ->
    anyBindsLevel target params || check (shadowed || anyInLevelSet tracked params) body
  LetRec l binds body ->
    if l == target then true
    else
      let
        sh' = shadowed || Set.member l tracked
      in
        NEA.all (\(Tuple _ v) -> check sh' v) binds && check sh' body
  other -> syntaxAll (check shadowed) other

anyNonShadowedTracking
  :: Level
  -> Set Level
  -> Boolean
  -> (Boolean -> NeutralExpr -> Boolean)
  -> BackendSyntax NeutralExpr
  -> Boolean
anyNonShadowedTracking target tracked shadowed check = case _ of
  Let _ l val body ->
    check shadowed val || (l /= target && check (shadowed || Set.member l tracked) body)
  EffectBind _ l val body ->
    check shadowed val || (l /= target && check (shadowed || Set.member l tracked) body)
  Abs params body ->
    not (anyBindsLevelNea target params) && check (shadowed || anyInLevelSetNea tracked params) body
  UncurriedAbs params body ->
    not (anyBindsLevel target params) && check (shadowed || anyInLevelSet tracked params) body
  UncurriedEffectAbs params body ->
    not (anyBindsLevel target params) && check (shadowed || anyInLevelSet tracked params) body
  LetRec l binds body ->
    if l == target then false
    else
      let
        sh' = shadowed || Set.member l tracked
      in
        NEA.any (\(Tuple _ v) -> check sh' v) binds || check sh' body
  other -> syntaxAny (check shadowed) other

countLevel :: Level -> NeutralExpr -> Int
countLevel = countLevelCap top

hasFreeLevel :: Level -> NeutralExpr -> Boolean
hasFreeLevel target expr = countLevelCap 1 target expr > 0

bindsLevel :: Level -> NeutralExpr -> Boolean
bindsLevel target (NeutralExpr syntax) = case syntax of
  Let _ l val body -> l == target || bindsLevel target val || bindsLevel target body
  EffectBind _ l val body -> l == target || bindsLevel target val || bindsLevel target body
  Abs params body -> anyBindsLevelNea target params || bindsLevel target body
  UncurriedAbs params body -> anyBindsLevel target params || bindsLevel target body
  UncurriedEffectAbs params body -> anyBindsLevel target params || bindsLevel target body
  LetRec l binds body ->
    l == target
      || NEA.any (\(Tuple _ v) -> bindsLevel target v) binds
      || bindsLevel target body
  other -> syntaxAny (bindsLevel target) other

freeLevels :: NeutralExpr -> Set Level
freeLevels expr = freeLevelsDirect expr

mapNonShadowedOpt
  :: Level -> (NeutralExpr -> Maybe NeutralExpr) -> BackendSyntax NeutralExpr -> Maybe NeutralExpr
mapNonShadowedOpt target go syntax = case syntax of
  Let ident l val body ->
    let
      mv = go val
      mb = if l == target then Nothing else go body
    in
      case mv, mb of
        Nothing, Nothing -> Nothing
        _, _ -> Just (NeutralExpr (Let ident l (fromMaybe val mv) (fromMaybe body mb)))
  EffectBind ident l val body ->
    let
      mv = go val
      mb = if l == target then Nothing else go body
    in
      case mv, mb of
        Nothing, Nothing -> Nothing
        _, _ -> Just (NeutralExpr (EffectBind ident l (fromMaybe val mv) (fromMaybe body mb)))
  Abs params body ->
    if anyBindsLevelNea target params then Nothing
    else map (\b' -> NeutralExpr (Abs params b')) (go body)
  UncurriedAbs params body ->
    if anyBindsLevel target params then Nothing
    else map (\b' -> NeutralExpr (UncurriedAbs params b')) (go body)
  UncurriedEffectAbs params body ->
    if anyBindsLevel target params then Nothing
    else map (\b' -> NeutralExpr (UncurriedEffectAbs params b')) (go body)
  LetRec l _ _ ->
    if l == target then Nothing
    else
      case mapSyntaxOpt go syntax of
        Nothing -> Nothing
        Just s' -> Just (NeutralExpr s')
  other -> case mapSyntaxOpt go other of
    Nothing -> Nothing
    Just s' -> Just (NeutralExpr s')

stateNonShadowedOpt
  :: forall s
   . Level
  -> (s -> NeutralExpr -> Maybe (Tuple s NeutralExpr))
  -> s
  -> BackendSyntax NeutralExpr
  -> Maybe (Tuple s NeutralExpr)
stateNonShadowedOpt target go s0 syntax = case syntax of
  Let ident l val body -> case go s0 val of
    Nothing ->
      if l == target then Nothing
      else case go s0 body of
        Nothing -> Nothing
        Just (Tuple s1 b') -> Just (Tuple s1 (NeutralExpr (Let ident l val b')))
    Just (Tuple s1 v') ->
      if l == target then Just (Tuple s1 (NeutralExpr (Let ident l v' body)))
      else case go s1 body of
        Nothing -> Just (Tuple s1 (NeutralExpr (Let ident l v' body)))
        Just (Tuple s2 b') -> Just (Tuple s2 (NeutralExpr (Let ident l v' b')))
  EffectBind ident l val body -> case go s0 val of
    Nothing ->
      if l == target then Nothing
      else case go s0 body of
        Nothing -> Nothing
        Just (Tuple s1 b') -> Just (Tuple s1 (NeutralExpr (EffectBind ident l val b')))
    Just (Tuple s1 v') ->
      if l == target then Just (Tuple s1 (NeutralExpr (EffectBind ident l v' body)))
      else case go s1 body of
        Nothing -> Just (Tuple s1 (NeutralExpr (EffectBind ident l v' body)))
        Just (Tuple s2 b') -> Just (Tuple s2 (NeutralExpr (EffectBind ident l v' b')))
  Abs params body ->
    if anyBindsLevelNea target params then Nothing
    else case go s0 body of
      Nothing -> Nothing
      Just (Tuple s1 b') -> Just (Tuple s1 (NeutralExpr (Abs params b')))
  UncurriedAbs params body ->
    if anyBindsLevel target params then Nothing
    else case go s0 body of
      Nothing -> Nothing
      Just (Tuple s1 b') -> Just (Tuple s1 (NeutralExpr (UncurriedAbs params b')))
  UncurriedEffectAbs params body ->
    if anyBindsLevel target params then Nothing
    else case go s0 body of
      Nothing -> Nothing
      Just (Tuple s1 b') -> Just (Tuple s1 (NeutralExpr (UncurriedEffectAbs params b')))
  LetRec l binds body ->
    if l == target then Nothing
    else
      let
        goBind s (Tuple id v) = case go s v of
          Nothing -> Nothing
          Just (Tuple s' v') -> Just (Tuple s' (Tuple id v'))
      in
        case stateNeaOpt goBind s0 binds of
          Nothing -> case go s0 body of
            Nothing -> Nothing
            Just (Tuple s1 b') -> Just (Tuple s1 (NeutralExpr (LetRec l binds b')))
          Just (Tuple s1 bs') -> case go s1 body of
            Nothing -> Just (Tuple s1 (NeutralExpr (LetRec l bs' body)))
            Just (Tuple s2 b') -> Just (Tuple s2 (NeutralExpr (LetRec l bs' b')))
  other -> case stateSyntaxOpt go s0 other of
    Nothing -> Nothing
    Just (Tuple s1 s') -> Just (Tuple s1 (NeutralExpr s'))

mapNonShadowed
  :: Level -> (NeutralExpr -> NeutralExpr) -> BackendSyntax NeutralExpr -> NeutralExpr
mapNonShadowed target go = case _ of
  Let ident l val body ->
    NeutralExpr (Let ident l (go val) (if l == target then body else go body))
  EffectBind ident l val body ->
    NeutralExpr (EffectBind ident l (go val) (if l == target then body else go body))
  Abs params body ->
    NeutralExpr (Abs params (if anyBindsLevelNea target params then body else go body))
  UncurriedAbs params body ->
    NeutralExpr (UncurriedAbs params (if anyBindsLevel target params then body else go body))
  UncurriedEffectAbs params body ->
    NeutralExpr (UncurriedEffectAbs params (if anyBindsLevel target params then body else go body))
  LetRec l binds body ->
    if l == target then NeutralExpr (LetRec l binds body)
    else NeutralExpr (LetRec l (map (\(Tuple id v) -> Tuple id (go v)) binds) (go body))
  other -> NeutralExpr (map go other)

traverseNonShadowed
  :: forall m
   . Applicative m
  => Level
  -> (NeutralExpr -> m NeutralExpr)
  -> BackendSyntax NeutralExpr
  -> m NeutralExpr
traverseNonShadowed target go = case _ of
  Let ident l v b ->
    (\v' b' -> NeutralExpr (Let ident l v' b'))
      <$> go v
      <*> (if l == target then pure b else go b)
  EffectBind ident l v b ->
    (\v' b' -> NeutralExpr (EffectBind ident l v' b'))
      <$> go v
      <*> (if l == target then pure b else go b)
  Abs params b ->
    if anyBindsLevel target (NEA.toArray params) then pure (NeutralExpr (Abs params b))
    else (\b' -> NeutralExpr (Abs params b')) <$> go b
  UncurriedAbs params b ->
    if anyBindsLevel target params then pure (NeutralExpr (UncurriedAbs params b))
    else (\b' -> NeutralExpr (UncurriedAbs params b')) <$> go b
  UncurriedEffectAbs params b ->
    if anyBindsLevel target params then pure (NeutralExpr (UncurriedEffectAbs params b))
    else (\b' -> NeutralExpr (UncurriedEffectAbs params b')) <$> go b
  LetRec l binds b ->
    if l == target then pure (NeutralExpr (LetRec l binds b))
    else
      (\binds' b' -> NeutralExpr (LetRec l binds' b'))
        <$> traverse (\(Tuple id v) -> Tuple id <$> go v) binds
        <*> go b
  other -> NeutralExpr <$> traverse go other

replaceLevelWithExpr :: Level -> NeutralExpr -> NeutralExpr -> NeutralExpr
replaceLevelWithExpr target replacement expr = fromMaybe expr (go expr)
  where
  go (NeutralExpr syntax) = case syntax of
    Local _ l -> if l == target then Just replacement else Nothing
    other -> mapNonShadowedOpt target go other

renameLevel :: Level -> Level -> NeutralExpr -> NeutralExpr
renameLevel oldLvl newLvl expr =
  if oldLvl == newLvl then expr
  else fromMaybe expr (go expr)
  where
  go (NeutralExpr syntax) = case syntax of
    Local id l -> if l == oldLvl then Just (NeutralExpr (Local id newLvl)) else Nothing
    other -> mapNonShadowedOpt oldLvl go other

renameLevelWithIdent :: Level -> Maybe Ident -> Level -> NeutralExpr -> NeutralExpr
renameLevelWithIdent old newId newLvl expr = fromMaybe expr (go expr)
  where
  go (NeutralExpr syntax) = case syntax of
    Local _ l -> if l == old then Just (NeutralExpr (Local newId newLvl)) else Nothing
    other -> mapNonShadowedOpt old go other

descendLocals
  :: forall m
   . Applicative m
  => (Set Binder -> NeutralExpr -> m NeutralExpr)
  -> Set Binder
  -> BackendSyntax NeutralExpr
  -> m NeutralExpr
descendLocals recur available syntax = NeutralExpr <$> case syntax of
  Abs args body -> Abs args <$> recur (Set.union available (Set.fromFoldable args)) body
  UncurriedAbs args body ->
    UncurriedAbs args <$> recur (Set.union available (Set.fromFoldable args)) body
  UncurriedEffectAbs args body ->
    UncurriedEffectAbs args <$> recur (Set.union available (Set.fromFoldable args)) body
  Let ident l value body ->
    Let ident l <$> recur available value <*> recur (Set.insert (Tuple ident l) available) body
  EffectBind ident l value body ->
    EffectBind ident l
      <$> recur available value
      <*> recur (Set.insert (Tuple ident l) available) body
  LetRec l bindings body ->
    let
      outside =
        foldl (\s (Tuple ident _) -> Set.delete (Tuple (Just ident) l) s) available bindings
    in
      LetRec l <$> traverse (traverse (recur outside)) bindings <*> recur outside body
  _ -> traverse (recur available) syntax
