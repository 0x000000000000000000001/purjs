-- | Shared staged-function peeling, same-module and cross-module static record
-- | dictionary extraction, purity checks, and capture-avoiding instantiation
-- | for `Purjs.TastPass.StaticSpec`.
module Purjs.TastPass.StaticSpec.Support
  ( ParamStage(..)
  , StagedFn
  , StaticDict
  , StaticDicts
  , collectAccessedLevels
  , collectCalledLevels
  , collectExportedStaticDicts
  , collectStaticDicts
  , hasEffects
  , hasLetRec
  , instantiateStaged
  , isInlDict
  , isRecDict
  , isSpecialDict
  , isStaticDictRef
  , lookupExportedInl
  , lookupExportedRec
  , lookupStaticDictProp
  , peelStagedFn
  , inlEntryKey
  , recEntryKey
  ) where

import Prelude

import Control.Monad.State (State, evalState, get, modify_)
import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Foldable (any, foldl, foldr)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Purjs.Budget as Budget
import Purjs.Foreign.Contracts (knownRegistryContracts)
import Purjs.TastPass.Common.NeutralExpr
  ( Binder
  , LetFrame
  , bounded
  , extractLetFrames
  , peel
  , rewrapLetFrames
  )
import Purjs.TastPass.Common.Scope (freeLevels, replaceLevelWithExpr)
import PureScript.Backend.Optimizer.Convert (BackendModule)
import PureScript.Backend.Optimizer.CoreFn
  ( Ident
  , Literal(..)
  , ModuleName(..)
  , Prop(..)
  , Qualified(..)
  )
import PureScript.Backend.Optimizer.Semantics (NeutralExpr(..))
import PureScript.Backend.Optimizer.Syntax (BackendAccessor(..), BackendSyntax(..), Level(..))

data ParamStage
  = StageAbs (Array Binder)
  | StageLet Binder NeutralExpr

type StagedFn =
  { stages :: Array ParamStage
  , params :: Array Binder
  , body :: NeutralExpr
  }

type StaticDict =
  { frames :: Array LetFrame
  , props :: Array (Prop NeutralExpr)
  }

-- | Qualified dictionary map supporting both same-module and cross-module
-- | pure static record dictionaries (e.g. typeclass dictionaries).
type StaticDicts = Map (Qualified Ident) StaticDict

peelStagedFn :: NeutralExpr -> StagedFn
peelStagedFn = go [] []
  where
  go stages params expr = case peel expr of
    Abs ps body ->
      let
        arr = NEA.toArray ps
      in
        go (A.snoc stages (StageAbs arr)) (params <> arr) body
    UncurriedAbs ps body ->
      go (A.snoc stages (StageAbs ps)) (params <> ps) body
    Let ident lvl val body | not (hasEffects val) && not (hasLetRec val) ->
      go (A.snoc stages (StageLet (Tuple ident lvl) val)) params body
    _ -> { stages, params, body: expr }

hasEffects :: NeutralExpr -> Boolean
hasEffects (NeutralExpr syntax) = case syntax of
  EffectBind _ _ _ _ -> true
  EffectPure _ -> true
  EffectDefer _ -> true
  PrimEffect _ -> true
  UncurriedEffectAbs _ _ -> true
  UncurriedEffectApp _ _ -> true
  other -> any hasEffects other

hasLetRec :: NeutralExpr -> Boolean
hasLetRec (NeutralExpr syntax) = case syntax of
  LetRec _ _ _ -> true
  other -> any hasLetRec other

mentionsAnyLocal :: ModuleName -> Set Ident -> NeutralExpr -> Boolean
mentionsAnyLocal mn names (NeutralExpr syntax) = case syntax of
  Var (Qualified (Just m) i) | m == mn -> Set.member i names
  other -> any (mentionsAnyLocal mn names) other

collectStaticDicts :: BackendModule -> StaticDicts
collectStaticDicts mod = foldl addGroup Map.empty mod.bindings
  where
  addGroup acc g
    | g.recursive = acc
    | otherwise = foldl addBinding acc g.bindings

  addBinding acc (Tuple ident expr) =
    let
      Tuple frames inner = extractLetFrames expr
    in
      case peel inner of
        Lit (LitRecord props)
          | not (A.null props)
          , bounded Budget.scanNodes expr
          , not (hasEffects expr)
          , not (hasLetRec expr) ->
              Map.insert (Qualified (Just mod.name) ident) { frames, props } acc
        _ -> acc

-- | Reserved sentinel keys inside `StaticDict` carrying exported small
-- | self-recursive bindings (`recEntryKey`) or small non-recursive pure
-- | HOFs/helpers (`inlEntryKey`) for cross-module specialization & inlining.
recEntryKey :: String
recEntryKey = "$__purjs_rec__"

inlEntryKey :: String
inlEntryKey = "$__purjs_inl__"

isRecDict :: StaticDict -> Boolean
isRecDict dict = case dict.props of
  [ Prop k _ ] -> k == recEntryKey
  _ -> false

isInlDict :: StaticDict -> Boolean
isInlDict dict = case dict.props of
  [ Prop k _ ] -> k == inlEntryKey
  _ -> false

isSpecialDict :: StaticDict -> Boolean
isSpecialDict dict = isRecDict dict || isInlDict dict

lookupExportedRec :: StaticDicts -> Qualified Ident -> Maybe NeutralExpr
lookupExportedRec dicts qual = case Map.lookup qual dicts of
  Just { frames: [], props: [ Prop k expr ] } | k == recEntryKey -> Just expr
  _ -> Nothing

lookupExportedInl :: StaticDicts -> Qualified Ident -> Maybe NeutralExpr
lookupExportedInl dicts qual = case Map.lookup qual dicts of
  Just { frames: [], props: [ Prop k expr ] } | k == inlEntryKey -> Just expr
  _ -> Nothing

-- | Extract exported, closed, private-free static record dictionaries,
-- | small self-recursive bindings, and small non-recursive HOFs/helpers from a
-- | finished module so downstream modules can specialize and inline cleanly.
collectExportedStaticDicts :: Set Ident -> BackendModule -> StaticDicts
collectExportedStaticDicts privateNames mod = foldl addGroup Map.empty mod.bindings
  where
  addGroup acc g
    | g.recursive = case g.bindings of
        [ Tuple ident expr ] -> addExportedRec mod.name privateNames acc ident expr
        _ -> acc
    | otherwise = foldl (addExportedBinding mod.name privateNames) acc g.bindings

addExportedRec :: ModuleName -> Set Ident -> StaticDicts -> Ident -> NeutralExpr -> StaticDicts
addExportedRec modName privateNames acc ident expr
  | Set.member ident privateNames = acc
  | bounded 256 expr
  , Set.isEmpty (freeLevels expr)
  , not (hasEffects expr)
  , not (hasLetRec expr)
  , not (mentionsAnyLocal modName privateNames expr) =
      let
        k = A.length (peelStagedFn expr).params
      in
        if k >= 2 && k <= Budget.letRecLiftMaxParams then
          Map.insert (Qualified (Just modName) ident)
            { frames: [], props: [ Prop recEntryKey expr ] }
            acc
        else acc
  | otherwise = acc

addExportedBinding
  :: ModuleName -> Set Ident -> StaticDicts -> Tuple Ident NeutralExpr -> StaticDicts
addExportedBinding modName privateNames acc (Tuple ident expr)
  | Set.member ident privateNames = acc
  | otherwise =
      let
        Tuple frames inner = extractLetFrames expr
      in
        case peel inner of
          Lit (LitRecord props)
            | not (A.null props)
            , bounded Budget.inlineBody expr
            , Set.isEmpty (freeLevels expr)
            , not (hasEffects expr)
            , not (hasLetRec expr)
            , not (mentionsAnyLocal modName privateNames expr) ->
                Map.insert (Qualified (Just modName) ident) { frames, props } acc
          _ -> addExportedInl modName privateNames acc ident expr

addExportedInl :: ModuleName -> Set Ident -> StaticDicts -> Ident -> NeutralExpr -> StaticDicts
addExportedInl modName privateNames acc ident expr
  | (Map.member modName knownRegistryContracts && modName /= ModuleName "Data.Show")
      || modName == ModuleName "Effect"
      || modName == ModuleName "Control.Monad.ST.Internal" = acc
  | bounded 96 expr
  , Set.isEmpty (freeLevels expr)
  , not (hasEffects expr)
  , not (hasLetRec expr)
  , not (mentionsAnyLocal modName privateNames expr) =
      let
        fn = peelStagedFn expr
        k = A.length fn.params
        stageCalled = case _ of
          StageLet _ v -> collectCalledLevels v
          StageAbs _ -> Set.empty
        stageAccessed = case _ of
          StageLet _ v -> collectAccessedLevels v
          StageAbs _ -> Set.empty
        called = Set.unions ([ collectCalledLevels fn.body ] <> map stageCalled fn.stages)
        accessed = Set.unions ([ collectAccessedLevels fn.body ] <> map stageAccessed fn.stages)
        hasParamUse = A.any (\(Tuple _ l) -> Set.member l called || Set.member l accessed) fn.params
      in
        if k >= 1 && k <= 6 && (hasParamUse || bounded 48 expr) then
          Map.insert (Qualified (Just modName) ident)
            { frames: [], props: [ Prop inlEntryKey expr ] }
            acc
        else acc
  | otherwise = acc

isStaticDictRef :: StaticDicts -> NeutralExpr -> Boolean
isStaticDictRef dicts expr = case peel expr of
  Var qual -> case Map.lookup qual dicts of
    Just d -> not (isSpecialDict d)
    Nothing -> false
  _ -> false

lookupStaticDictProp :: StaticDicts -> Qualified Ident -> String -> Maybe NeutralExpr
lookupStaticDictProp dicts qual prop = do
  dict <- Map.lookup qual dicts
  if isSpecialDict dict then Nothing
  else do
    Prop _ val <- A.find (\(Prop k _) -> k == prop) dict.props
    let wrapped = rewrapLetFrames dict.frames val
    if bounded Budget.inlineBody wrapped then Just wrapped else Nothing

collectCalledLevels :: NeutralExpr -> Set Level
collectCalledLevels (NeutralExpr syntax) = case syntax of
  App fn args ->
    let
      headSet = case peel fn of
        Local _ l -> Set.singleton l
        _ -> Set.empty
    in
      Set.unions ([ headSet, collectCalledLevels fn ] <> map collectCalledLevels (NEA.toArray args))
  UncurriedApp fn args ->
    let
      headSet = case peel fn of
        Local _ l -> Set.singleton l
        _ -> Set.empty
    in
      Set.unions ([ headSet, collectCalledLevels fn ] <> map collectCalledLevels args)
  other -> foldl (\acc c -> Set.union acc (collectCalledLevels c)) Set.empty other

collectAccessedLevels :: NeutralExpr -> Set Level
collectAccessedLevels (NeutralExpr syntax) = case syntax of
  Accessor target (GetProp _) ->
    let
      headSet = case peel target of
        Local _ l -> Set.singleton l
        _ -> Set.empty
    in
      Set.union headSet (collectAccessedLevels target)
  other -> foldl (\acc c -> Set.union acc (collectAccessedLevels c)) Set.empty other

instantiateStaged :: Int -> StagedFn -> Array NeutralExpr -> NeutralExpr
instantiateStaged startLvl fn args = evalState (goStages Map.empty fn.stages args) startLvl
  where
  goStages :: Map Binder Level -> Array ParamStage -> Array NeutralExpr -> State Int NeutralExpr
  goStages env stages remArgs = case A.uncons stages of
    Nothing -> do
      body' <- renameExpr env fn.body
      pure case NEA.fromArray remArgs of
        Just ne -> NeutralExpr (App body' ne)
        Nothing -> body'
    Just { head: StageLet b@(Tuple mbId _) val, tail } -> do
      val' <- renameExpr env val
      l' <- freshLvl
      rest <- goStages (Map.insert b l' env) tail remArgs
      pure (NeutralExpr (Let mbId l' val' rest))
    Just { head: StageAbs bs, tail } -> do
      let k = min (A.length bs) (A.length remArgs)
      let supplied = A.take k bs
      let leftover = A.drop k bs
      Tuple env1 letPairs <- bindSupplied env supplied (A.take k remArgs)
      if A.null leftover then do
        rest <- goStages env1 tail (A.drop k remArgs)
        pure (applyBoundArgs letPairs rest)
      else do
        Tuple env2 remFresh <- freshenAll env1 leftover
        rest <- goStages env2 tail []
        let
          absNode = case NEA.fromArray remFresh of
            Just ne -> NeutralExpr (Abs ne rest)
            Nothing -> rest
        pure (applyBoundArgs letPairs absNode)

  bindSupplied env bs xs = goBind env (A.zip bs xs) []
    where
    goBind cur pairs acc = case A.uncons pairs of
      Nothing -> pure (Tuple cur acc)
      Just { head: Tuple b arg, tail } -> do
        Tuple cur' b' <- freshenPair cur b
        goBind cur' tail (A.snoc acc (Tuple b' arg))

  applyBoundArgs pairs inner =
    foldr
      ( \(Tuple (Tuple mbId l) v) acc -> case peel v of
          Var _ -> replaceLevelWithExpr l v acc
          _ -> NeutralExpr (Let mbId l v acc)
      )
      inner
      pairs

freshLvl :: State Int Level
freshLvl = do
  n <- get
  modify_ (_ + 1)
  pure (Level n)

freshenPair :: Map Binder Level -> Binder -> State Int (Tuple (Map Binder Level) Binder)
freshenPair env b@(Tuple mbId _) = do
  l' <- freshLvl
  pure (Tuple (Map.insert b l' env) (Tuple mbId l'))

freshenAll
  :: Map Binder Level -> Array Binder -> State Int (Tuple (Map Binder Level) (Array Binder))
freshenAll env bs = goF env bs []
  where
  goF cur arr acc = case A.uncons arr of
    Nothing -> pure (Tuple cur acc)
    Just { head: b, tail } -> do
      Tuple cur' b' <- freshenPair cur b
      goF cur' tail (A.snoc acc b')

renameExpr :: Map Binder Level -> NeutralExpr -> State Int NeutralExpr
renameExpr env expr@(NeutralExpr syntax) = case syntax of
  Local mbId l -> case Map.lookup (Tuple mbId l) env of
    Just l' -> pure (NeutralExpr (Local mbId l'))
    Nothing -> pure expr
  Let mbId l v b -> do
    v' <- renameExpr env v
    l' <- freshLvl
    b' <- renameExpr (Map.insert (Tuple mbId l) l' env) b
    pure (NeutralExpr (Let mbId l' v' b'))
  EffectBind mbId l v b -> do
    v' <- renameExpr env v
    l' <- freshLvl
    b' <- renameExpr (Map.insert (Tuple mbId l) l' env) b
    pure (NeutralExpr (EffectBind mbId l' v' b'))
  Abs ps b -> do
    Tuple env' ps' <- freshenAll env (NEA.toArray ps)
    b' <- renameExpr env' b
    pure case NEA.fromArray ps' of
      Just ne -> NeutralExpr (Abs ne b')
      Nothing -> b'
  UncurriedAbs ps b -> do
    Tuple env' ps' <- freshenAll env ps
    b' <- renameExpr env' b
    pure (NeutralExpr (UncurriedAbs ps' b'))
  UncurriedEffectAbs ps b -> do
    Tuple env' ps' <- freshenAll env ps
    b' <- renameExpr env' b
    pure (NeutralExpr (UncurriedEffectAbs ps' b'))
  LetRec l binds b -> do
    l' <- freshLvl
    let
      env' = foldl (\acc (Tuple id _) -> Map.insert (Tuple (Just id) l) l' acc) env
        (NEA.toArray binds)
    binds' <- traverse (\(Tuple id v) -> Tuple id <$> renameExpr env' v) binds
    b' <- renameExpr env' b
    pure (NeutralExpr (LetRec l' binds' b'))
  other -> NeutralExpr <$> traverse (renameExpr env) other
