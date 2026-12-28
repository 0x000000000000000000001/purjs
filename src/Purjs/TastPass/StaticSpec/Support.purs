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

import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Foldable (foldl, foldr)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.Budget as Budget
import Purjs.Foreign.Contracts (knownRegistryContracts)
import Purjs.TastPass.Common.Freshen (freshenWithEnvDirect)
import Purjs.TastPass.Common.NeutralExpr
  ( Binder
  , LetFrame
  , bounded
  , extractLetFrames
  , peel
  , rewrapLetFrames
  )
import Purjs.TastPass.Common.Scope (freeLevels, replaceLevelWithExpr)
import Purjs.TastPass.Common.ScopeWalk (foldSyntax, syntaxAny)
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
  other -> syntaxAny hasEffects other

hasLetRec :: NeutralExpr -> Boolean
hasLetRec (NeutralExpr syntax) = case syntax of
  LetRec _ _ _ -> true
  other -> syntaxAny hasLetRec other

mentionsAnyLocal :: ModuleName -> Set Ident -> NeutralExpr -> Boolean
mentionsAnyLocal mn names (NeutralExpr syntax) = case syntax of
  Var (Qualified (Just m) i) | m == mn -> Set.member i names
  other -> syntaxAny (mentionsAnyLocal mn names) other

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
        k = case peel expr of
          UncurriedAbs ps _ -> A.length ps
          _ -> A.length (peelStagedFn expr).params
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
  | bounded 64 expr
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
        if k >= 1 && k <= 6 && hasParamUse then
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
collectCalledLevels expr = addCalled Set.empty expr
  where
  addCalled acc (NeutralExpr syntax) = case syntax of
    App fn args ->
      let
        a0 = case peel fn of
          Local _ l -> if Set.member l acc then acc else Set.insert l acc
          _ -> acc
        a1 = addCalled a0 fn
      in
        foldl addCalled a1 (NEA.toArray args)
    UncurriedApp fn args ->
      let
        a0 = case peel fn of
          Local _ l -> if Set.member l acc then acc else Set.insert l acc
          _ -> acc
        a1 = addCalled a0 fn
      in
        foldl addCalled a1 args
    other -> foldSyntax addCalled acc other

collectAccessedLevels :: NeutralExpr -> Set Level
collectAccessedLevels expr = addAccessed Set.empty expr
  where
  addAccessed acc (NeutralExpr syntax) = case syntax of
    Accessor target (GetProp _) ->
      let
        a0 = case peel target of
          Local _ l -> if Set.member l acc then acc else Set.insert l acc
          _ -> acc
      in
        addAccessed a0 target
    other -> foldSyntax addAccessed acc other

instantiateStaged :: Int -> StagedFn -> Array NeutralExpr -> NeutralExpr
instantiateStaged startLvl fn args =
  let
    Tuple _ res = goStages Map.empty startLvl fn.stages args
  in
    res
  where
  goStages
    :: Map Binder Level -> Int -> Array ParamStage -> Array NeutralExpr -> Tuple Int NeutralExpr
  goStages env n0 stages remArgs = case A.uncons stages of
    Nothing ->
      let
        Tuple n1 body' = freshenWithEnvDirect env n0 fn.body
        out = case NEA.fromArray remArgs of
          Just ne -> NeutralExpr (App body' ne)
          Nothing -> body'
      in
        Tuple n1 out
    Just { head: StageLet b@(Tuple mbId _) val, tail } ->
      let
        Tuple n1 val' = freshenWithEnvDirect env n0 val
        l' = Level n1
        Tuple n2 rest = goStages (Map.insert b l' env) (n1 + 1) tail remArgs
      in
        Tuple n2 (NeutralExpr (Let mbId l' val' rest))
    Just { head: StageAbs bs, tail } ->
      let
        k = min (A.length bs) (A.length remArgs)
        supplied = A.take k bs
        leftover = A.drop k bs
        Tuple n1 (Tuple env1 letPairs) = bindSupplied env n0 supplied (A.take k remArgs)
      in
        if A.null leftover then
          let
            Tuple n2 rest = goStages env1 n1 tail (A.drop k remArgs)
          in
            Tuple n2 (applyBoundArgs letPairs rest)
        else
          let
            Tuple n2 (Tuple env2 remFresh) = freshenAll env1 n1 leftover
            Tuple n3 rest = goStages env2 n2 tail []
            absNode = case NEA.fromArray remFresh of
              Just ne -> NeutralExpr (Abs ne rest)
              Nothing -> rest
          in
            Tuple n3 (applyBoundArgs letPairs absNode)

  bindSupplied env0 n0 bs xs = goBind 0 env0 n0 []
    where
    len = min (A.length bs) (A.length xs)
    goBind i cur n acc
      | i >= len = Tuple n (Tuple cur acc)
      | otherwise = case A.index bs i, A.index xs i of
          Just b@(Tuple mbId _), Just arg ->
            let
              l' = Level n
              b' = Tuple mbId l'
            in
              goBind (i + 1) (Map.insert b l' cur) (n + 1) (A.snoc acc (Tuple b' arg))
          _, _ -> Tuple n (Tuple cur acc)

  freshenAll env0 n0 bs = goF 0 env0 n0 []
    where
    len = A.length bs
    goF i cur n acc
      | i >= len = Tuple n (Tuple cur acc)
      | otherwise = case A.index bs i of
          Just b@(Tuple mbId _) ->
            let
              l' = Level n
            in
              goF (i + 1) (Map.insert b l' cur) (n + 1) (A.snoc acc (Tuple mbId l'))
          Nothing -> Tuple n (Tuple cur acc)

  applyBoundArgs pairs inner =
    foldr
      ( \(Tuple (Tuple mbId l) v) acc -> case peel v of
          Var _ -> replaceLevelWithExpr l v acc
          _ -> NeutralExpr (Let mbId l v acc)
      )
      inner
      pairs
