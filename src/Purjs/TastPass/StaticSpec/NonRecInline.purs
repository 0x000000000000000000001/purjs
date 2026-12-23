-- | Non-recursive call-site inlining for higher-order CPS continuations,
-- | static dictionary arguments, tiny HOFs (including `Local` callbacks),
-- | ultra-tiny helpers, and cross-module exported HOFs, plus same-module &
-- | cross-module static dictionary field projection.
module Purjs.TastPass.StaticSpec.NonRecInline
  ( InlineCandidate
  , collectCrossCandidates
  , inlineModule
  , inlineModulePrepared
  ) where

import Prelude

import Control.Monad.State (State, evalState, get, modify_, runState)
import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Foldable (any, foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Purjs.Budget as Budget
import Purjs.TastPass.Common.Freshen (freshenBindersM)
import Purjs.TastPass.Common.NeutralExpr (bounded, collectFlatApps, peel)
import Purjs.TastPass.Common.Scope (maxLevel)
import Purjs.TastPass.StaticSpec.Support
  ( ParamStage(..)
  , StagedFn
  , StaticDicts
  , collectAccessedLevels
  , collectCalledLevels
  , hasEffects
  , hasLetRec
  , instantiateStaged
  , isStaticDictRef
  , lookupExportedInl
  , lookupStaticDictProp
  , peelStagedFn
  )
import PureScript.Backend.Optimizer.Convert (BackendModule)
import PureScript.Backend.Optimizer.CoreFn (Ident, Literal(..), ModuleName(..), Qualified(..))
import PureScript.Backend.Optimizer.Semantics (NeutralExpr(..))
import PureScript.Backend.Optimizer.Syntax (BackendAccessor(..), BackendSyntax(..), Level, Pair(..))

type InlineCandidate =
  { fn :: StagedFn
  , calledIndices :: Set Int
  , dictIndices :: Set Int
  , isSmall :: Boolean
  , isTiny :: Boolean
  , isUltraTiny :: Boolean
  }

type InlineEnv =
  { modName :: ModuleName
  , dicts :: StaticDicts
  , candidates :: Map (Qualified Ident) InlineCandidate
  , branchProducers :: Map Ident StagedFn
  }

type InlineState =
  { inlines :: Int
  , nextLvl :: Int
  , changed :: Boolean
  }

inlineModule :: StaticDicts -> BackendModule -> { module_ :: BackendModule, changed :: Boolean }
inlineModule dicts mod =
  inlineModulePrepared dicts (collectCrossCandidates mod.name dicts) mod

inlineModulePrepared
  :: StaticDicts
  -> Map (Qualified Ident) InlineCandidate
  -> BackendModule
  -> { module_ :: BackendModule, changed :: Boolean }
inlineModulePrepared dicts crossCands mod =
  let
    candidates = Map.union (collectLocalCandidates mod) crossCands
    branchProducers = collectBranchProducers mod
    env = { modName: mod.name, dicts, candidates, branchProducers }
  in
    if Map.isEmpty candidates && Map.isEmpty dicts then { module_: mod, changed: false }
    else
      let
        res = foldl (rewriteGroup env) { groups: [], changed: false } mod.bindings
      in
        { module_: mod { bindings = res.groups }, changed: res.changed }

collectBranchProducers :: BackendModule -> Map Ident StagedFn
collectBranchProducers mod = foldl addGroup Map.empty mod.bindings
  where
  addGroup acc g
    | g.recursive = acc
    | otherwise = foldl addBinding acc g.bindings
  addBinding acc (Tuple ident expr) =
    let
      fn = peelStagedFn expr
    in
      if
        A.length fn.params >= 1 && isBranchOfCallbacks fn.body
          && bounded Budget.moduleBindings expr
          && not (hasEffects expr)
          && not (hasLetRec expr) then
        Map.insert ident fn acc
      else acc
  isBranchOfCallbacks e = case peel e of
    Branch ps d -> NEA.all (\(Pair _ b) -> isInlineCallback Set.empty b) ps
      && isInlineCallback Set.empty d
    Let _ _ _ b -> isBranchOfCallbacks b
    _ -> false

buildCandidate :: Boolean -> Int -> NeutralExpr -> Maybe InlineCandidate
buildCandidate allowUltraTiny maxNodes expr =
  if not (bounded maxNodes expr) then Nothing
  else
    let
      fn = peelStagedFn expr
      nParams = A.length fn.params
    in
      if nParams < 1 || nParams > Budget.letRecLiftMaxParams || hasEffects expr || hasLetRec expr then
        Nothing
      else
        let
          calledLvls = Set.unions ([ collectCalledLevels fn.body ] <> map stageCalled fn.stages)
          accessedLvls = Set.unions
            ([ collectAccessedLevels fn.body ] <> map stageAccessed fn.stages)
          calledIndices = indexSet calledLvls fn.params
          dictIndices = indexSet accessedLvls fn.params
          isUltraTiny = allowUltraTiny && bounded 32 expr
        in
          if Set.isEmpty calledIndices && Set.isEmpty dictIndices && not isUltraTiny then Nothing
          else
            Just
              { fn
              , calledIndices
              , dictIndices
              , isSmall: bounded Budget.smallInlineMaxNodes expr
              , isTiny: bounded 72 expr
              , isUltraTiny
              }
  where
  stageCalled = case _ of
    StageLet _ v -> collectCalledLevels v
    StageAbs _ -> Set.empty

  stageAccessed = case _ of
    StageLet _ v -> collectAccessedLevels v
    StageAbs _ -> Set.empty

  indexSet lvls params = Set.fromFoldable $ A.mapMaybe identity $
    A.mapWithIndex (\i (Tuple _ l) -> if Set.member l lvls then Just i else Nothing) params

collectLocalCandidates :: BackendModule -> Map (Qualified Ident) InlineCandidate
collectLocalCandidates mod = foldl addGroup Map.empty mod.bindings
  where
  addGroup acc g
    | g.recursive = acc
    | otherwise = foldl addBinding acc g.bindings

  addBinding acc (Tuple ident expr) = case buildCandidate true Budget.proofNodes expr of
    Just cand -> Map.insert (Qualified (Just mod.name) ident) cand acc
    Nothing -> acc

collectCrossCandidates :: ModuleName -> StaticDicts -> Map (Qualified Ident) InlineCandidate
collectCrossCandidates ownMod dicts =
  foldl addEntry Map.empty (Map.toUnfoldable dicts :: Array (Tuple (Qualified Ident) _))
  where
  addEntry acc (Tuple q@(Qualified (Just m) _) _)
    | m == ownMod = acc
    | Just expr <- lookupExportedInl dicts q
    , Just cand <- buildCandidate false 64 expr =
        Map.insert q cand acc
    | otherwise = acc
  addEntry acc _ = acc

rewriteGroup
  :: InlineEnv
  -> { groups :: Array { recursive :: Boolean, bindings :: Array (Tuple Ident NeutralExpr) }
     , changed :: Boolean
     }
  -> { recursive :: Boolean, bindings :: Array (Tuple Ident NeutralExpr) }
  -> { groups :: Array { recursive :: Boolean, bindings :: Array (Tuple Ident NeutralExpr) }
     , changed :: Boolean
     }
rewriteGroup env acc g =
  let
    step bAcc (Tuple ident expr) =
      if not (bounded Budget.scanNodes expr) then
        bAcc { bindings = A.snoc bAcc.bindings (Tuple ident expr) }
      else
        let
          st0 = { inlines: 0, nextLvl: maxLevel expr + 1, changed: false }
          Tuple expr' st1 = runState (rewriteExpr env ident Set.empty expr) st0
        in
          { bindings: A.snoc bAcc.bindings (Tuple ident expr')
          , changed: bAcc.changed || st1.changed
          }
    res = foldl step { bindings: [], changed: false } g.bindings
  in
    { groups: A.snoc acc.groups (g { bindings = res.bindings })
    , changed: acc.changed || res.changed
    }

rewriteExpr
  :: InlineEnv
  -> Ident
  -> Set Level
  -> NeutralExpr
  -> State InlineState NeutralExpr
rewriteExpr env selfIdent knownCbs expr@(NeutralExpr syntax) = case syntax of
  Let mbId lvl val body -> do
    val' <- maybeInlineProducer env selfIdent knownCbs lvl val body
    let known' = if isInlineCallback knownCbs val' then Set.insert lvl knownCbs else knownCbs
    body' <- rewriteExpr env selfIdent known' body
    pure (NeutralExpr (Let mbId lvl val' body'))
  App _ _ -> rewriteApp env selfIdent knownCbs expr
  Accessor target acc@(GetProp prop) -> do
    target' <- rewriteExpr env selfIdent knownCbs target
    tryProjectDict env selfIdent target' acc prop
  other -> NeutralExpr <$> traverse (rewriteExpr env selfIdent knownCbs) other

maybeInlineProducer
  :: InlineEnv
  -> Ident
  -> Set Level
  -> Level
  -> NeutralExpr
  -> NeutralExpr
  -> State InlineState NeutralExpr
maybeInlineProducer env selfIdent knownCbs lvl val body = do
  val' <- rewriteExpr env selfIdent knownCbs val
  st <- get
  let Tuple head args = collectFlatApps val'
  case peel head of
    Var (Qualified (Just m) pIdent)
      | m == env.modName
      , pIdent /= selfIdent
      , st.inlines < Budget.inlineLimit
      , Just prod <- Map.lookup pIdent env.branchProducers
      , A.length args == A.length prod.params
      , passedToCandidate env lvl body -> do
          let inst = instantiateStaged st.nextLvl prod args
          let nextLvl = max st.nextLvl (maxLevel inst + 1)
          modify_ \s -> s { inlines = s.inlines + 1, nextLvl = nextLvl, changed = true }
          pure inst
    _ -> pure val'

tryProjectDict
  :: InlineEnv
  -> Ident
  -> NeutralExpr
  -> BackendAccessor
  -> String
  -> State InlineState NeutralExpr
tryProjectDict env selfIdent target' acc prop = do
  st <- get
  case peel target' of
    Var qual@(Qualified (Just m) d)
      | not (m == env.modName && d == selfIdent)
      , not (skipCrossProjection m)
      , st.inlines < Budget.inlineLimit
      , Just propExpr <- lookupStaticDictProp env.dicts qual prop -> do
          let fresh = evalState (freshenBindersM propExpr) st.nextLvl
          let nextLvl = max st.nextLvl (maxLevel fresh + 1)
          modify_ \s -> s { inlines = s.inlines + 1, nextLvl = nextLvl, changed = true }
          pure fresh
    _ -> pure (NeutralExpr (Accessor target' acc))
  where
  -- Keep primitive Ord/Eq/Effect/ST dictionary accessors intact so downstream
  -- `ArrayLoops` and `OrdDeforest` intrinsics recognize them cleanly.
  skipCrossProjection (ModuleName mn) =
    mNotSelf mn &&
      ( mn == "Data.Ord" || mn == "Data.Eq" || mn == "Effect"
          || mn == "Control.Monad.ST.Internal"
      )
  mNotSelf mn = ModuleName mn /= env.modName

rewriteApp
  :: InlineEnv
  -> Ident
  -> Set Level
  -> NeutralExpr
  -> State InlineState NeutralExpr
rewriteApp env selfIdent knownCbs expr = do
  let Tuple head rawArgs = collectFlatApps expr
  head' <- rewriteExpr env selfIdent knownCbs head
  args' <- traverse (rewriteExpr env selfIdent knownCbs) rawArgs
  st <- get
  case peel head' of
    Var q@(Qualified (Just m) fIdent)
      | not (m == env.modName && fIdent == selfIdent)
      , st.inlines < Budget.inlineLimit
      , Just cand <- Map.lookup q env.candidates
      , shouldInlineAtCall env.dicts knownCbs cand args' -> do
          let inst = instantiateStaged st.nextLvl cand.fn args'
          let nextLvl = max st.nextLvl (maxLevel inst + 1)
          modify_ \s -> s { inlines = s.inlines + 1, nextLvl = nextLvl, changed = true }
          pure inst
    _ -> pure case NEA.fromArray args' of
      Just ne -> NeutralExpr (App head' ne)
      Nothing -> head'

passedToCandidate :: InlineEnv -> Level -> NeutralExpr -> Boolean
passedToCandidate env target = go
  where
  go expr@(NeutralExpr syntax) = case syntax of
    App _ _ ->
      let
        Tuple head args = collectFlatApps expr
        matched = case peel head of
          Var q@(Qualified (Just _) _)
            | Just cand <- Map.lookup q env.candidates ->
                any identity
                  ( A.mapWithIndex (\i a -> Set.member i cand.calledIndices && isLocal target a)
                      args
                  )
          _ -> false
      in
        matched || go head || any go args
    other -> any go other
  isLocal l e = case peel e of
    Local _ actual -> actual == l
    _ -> false

shouldInlineAtCall
  :: StaticDicts -> Set Level -> InlineCandidate -> Array NeutralExpr -> Boolean
shouldInlineAtCall dicts knownCbs cand args =
  ( Set.isEmpty cand.calledIndices && Set.isEmpty cand.dictIndices && cand.isUltraTiny
      && A.length args >= A.length cand.fn.params
  )
    || any identity (A.mapWithIndex matchArg args)
  where
  matchArg i arg =
    ( Set.member i cand.calledIndices &&
        ( isInlineCallback knownCbs arg
            || (cand.isSmall && isKnownFnOrPartialApp arg)
            || (cand.isTiny && isLocalParam arg)
        )
    )
      || (Set.member i cand.dictIndices && isStaticDictArg dicts arg)

isLocalParam :: NeutralExpr -> Boolean
isLocalParam expr = case peel expr of
  Local _ _ -> true
  _ -> false

isKnownFnOrPartialApp :: NeutralExpr -> Boolean
isKnownFnOrPartialApp expr = case peel expr of
  Var _ -> true
  App fn _ -> case peel fn of
    Var _ -> true
    App _ _ -> true
    _ -> false
  _ -> false

isInlineCallback :: Set Level -> NeutralExpr -> Boolean
isInlineCallback knownCbs expr = case peel expr of
  Abs _ _ -> true
  UncurriedAbs _ _ -> true
  Local _ l -> Set.member l knownCbs
  Branch pairs def ->
    NEA.all (\(Pair _ b) -> isInlineCallback knownCbs b) pairs && isInlineCallback knownCbs def
  Let _ _ _ body -> isInlineCallback knownCbs body
  _ -> false

isStaticDictArg :: StaticDicts -> NeutralExpr -> Boolean
isStaticDictArg dicts expr = case peel expr of
  Lit (LitRecord _) -> true
  Let _ _ _ inner -> isStaticDictArg dicts inner
  _ -> isStaticDictRef dicts expr
