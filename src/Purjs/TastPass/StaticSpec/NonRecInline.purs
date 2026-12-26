-- | Non-recursive call-site inlining for higher-order CPS continuations,
-- | static dictionary arguments, tiny HOFs (including `Local` callbacks),
-- | ultra-tiny helpers, and cross-module exported HOFs, plus same-module &
-- | cross-module static dictionary field projection.
module Purjs.TastPass.StaticSpec.NonRecInline
  ( InlineCandidate
  , collectCrossCandidates
  , inlineModule
  , inlineModulePrepared
  , inlineModulePreparedTracked
  ) where

import Prelude

import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.Budget as Budget
import Purjs.TastPass.Common.Freshen (freshenBindersDirect)
import Purjs.TastPass.Common.NeutralExpr (appSpineHead, bounded, collectFlatApps, peel)
import Purjs.TastPass.Common.Scope (maxLevel)
import Purjs.TastPass.Common.ScopeWalk (stateArrayOpt, stateSyntaxOpt, syntaxAny)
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
    Tuple _ res = inlineModulePreparedTracked dicts crossCands mod
  in
    res

inlineModulePreparedTracked
  :: StaticDicts
  -> Map (Qualified Ident) InlineCandidate
  -> BackendModule
  -> Tuple (Set Ident) { module_ :: BackendModule, changed :: Boolean }
inlineModulePreparedTracked dicts crossCands mod =
  let
    candidates = Map.union (collectLocalCandidates mod) crossCands
    branchProducers = collectBranchProducers mod
    env = { modName: mod.name, dicts, candidates, branchProducers }
  in
    if Map.isEmpty candidates && Map.isEmpty dicts then
      Tuple Set.empty { module_: mod, changed: false }
    else
      case stateArrayOpt (rewriteGroupOpt env) Set.empty mod.bindings of
        Nothing -> Tuple Set.empty { module_: mod, changed: false }
        Just (Tuple dirty groups') ->
          Tuple dirty { module_: mod { bindings = groups' }, changed: true }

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

rewriteGroupOpt
  :: InlineEnv
  -> Set Ident
  -> { recursive :: Boolean, bindings :: Array (Tuple Ident NeutralExpr) }
  -> Maybe (Tuple (Set Ident) { recursive :: Boolean, bindings :: Array (Tuple Ident NeutralExpr) })
rewriteGroupOpt env dirty0 g =
  case stateArrayOpt stepBind dirty0 g.bindings of
    Nothing -> Nothing
    Just (Tuple dirty1 bs') -> Just (Tuple dirty1 (g { bindings = bs' }))
  where
  stepBind dirty (Tuple ident expr)
    | not (bounded Budget.scanNodes expr) = Nothing
    | otherwise =
        let
          st0 = { inlines: 0, nextLvl: -1, changed: false }
        in
          case rewriteExprOpt env expr ident Set.empty st0 expr of
            Nothing -> Nothing
            Just (Tuple _ expr') -> Just (Tuple (Set.insert ident dirty) (Tuple ident expr'))

ensureNextLvl :: NeutralExpr -> Int -> Int
ensureNextLvl root n
  | n < 0 = maxLevel root + 1
  | otherwise = n

rewriteExprOpt
  :: InlineEnv
  -> NeutralExpr
  -> Ident
  -> Set Level
  -> InlineState
  -> NeutralExpr
  -> Maybe (Tuple InlineState NeutralExpr)
rewriteExprOpt env root selfIdent knownCbs st0 expr@(NeutralExpr syntax) = case syntax of
  Let mbId lvl val body ->
    let
      Tuple valChanged (Tuple st1 val') =
        case maybeInlineProducerOpt env root selfIdent knownCbs lvl val body st0 of
          Nothing -> Tuple false (Tuple st0 val)
          Just (Tuple s' v') -> Tuple true (Tuple s' v')
      known' = if isInlineCallback knownCbs val' then Set.insert lvl knownCbs else knownCbs
    in
      case rewriteExprOpt env root selfIdent known' st1 body of
        Nothing ->
          if valChanged then Just (Tuple st1 (NeutralExpr (Let mbId lvl val' body)))
          else Nothing
        Just (Tuple st2 body') ->
          Just (Tuple st2 (NeutralExpr (Let mbId lvl val' body')))
  App _ _ -> rewriteAppOpt env root selfIdent knownCbs st0 expr
  Accessor target acc@(GetProp prop) ->
    case rewriteExprOpt env root selfIdent knownCbs st0 target of
      Nothing -> tryProjectDictOpt env root selfIdent target prop st0
      Just (Tuple st1 target') ->
        case tryProjectDictOpt env root selfIdent target' prop st1 of
          Just res -> Just res
          Nothing -> Just (Tuple st1 (NeutralExpr (Accessor target' acc)))
  other -> case stateSyntaxOpt (rewriteExprOpt env root selfIdent knownCbs) st0 other of
    Nothing -> Nothing
    Just (Tuple st1 s1) -> Just (Tuple st1 (NeutralExpr s1))

maybeInlineProducerOpt
  :: InlineEnv
  -> NeutralExpr
  -> Ident
  -> Set Level
  -> Level
  -> NeutralExpr
  -> NeutralExpr
  -> InlineState
  -> Maybe (Tuple InlineState NeutralExpr)
maybeInlineProducerOpt env root selfIdent knownCbs lvl val body st0 =
  let
    Tuple valChanged (Tuple st1 val') = case rewriteExprOpt env root selfIdent knownCbs st0 val of
      Nothing -> Tuple false (Tuple st0 val)
      Just (Tuple s' v') -> Tuple true (Tuple s' v')
  in
    if Map.isEmpty env.branchProducers || st1.inlines >= Budget.inlineLimit then
      if valChanged then Just (Tuple st1 val') else Nothing
    else case peel (appSpineHead val') of
      Var (Qualified (Just m) pIdent)
        | m == env.modName
        , pIdent /= selfIdent
        , Just prod <- Map.lookup pIdent env.branchProducers ->
            let
              Tuple _ args = collectFlatApps val'
            in
              if A.length args == A.length prod.params && passedToCandidate env lvl body then
                let
                  baseLvl = ensureNextLvl root st1.nextLvl
                  inst = instantiateStaged baseLvl prod args
                  nextLvl = max baseLvl (maxLevel inst + 1)
                in
                  Just
                    ( Tuple (st1 { inlines = st1.inlines + 1, nextLvl = nextLvl, changed = true })
                        inst
                    )
              else if valChanged then Just (Tuple st1 val')
              else Nothing
      _ -> if valChanged then Just (Tuple st1 val') else Nothing

tryProjectDictOpt
  :: InlineEnv
  -> NeutralExpr
  -> Ident
  -> NeutralExpr
  -> String
  -> InlineState
  -> Maybe (Tuple InlineState NeutralExpr)
tryProjectDictOpt env root selfIdent target' prop st = case peel target' of
  Var qual@(Qualified (Just m) d)
    | not (m == env.modName && d == selfIdent)
    , not (skipCrossProjection m)
    , st.inlines < Budget.inlineLimit
    , Just propExpr <- lookupStaticDictProp env.dicts qual prop ->
        let
          baseLvl = ensureNextLvl root st.nextLvl
          Tuple _ fresh = freshenBindersDirect baseLvl propExpr
          nextLvl = max baseLvl (maxLevel fresh + 1)
        in
          Just
            ( Tuple (st { inlines = st.inlines + 1, nextLvl = nextLvl, changed = true })
                fresh
            )
  _ -> Nothing
  where
  skipCrossProjection (ModuleName mn) =
    mNotSelf mn &&
      ( mn == "Data.Ord" || mn == "Data.Eq" || mn == "Effect"
          || mn == "Control.Monad.ST.Internal"
      )
  mNotSelf mn = ModuleName mn /= env.modName

rewriteAppOpt
  :: InlineEnv
  -> NeutralExpr
  -> Ident
  -> Set Level
  -> InlineState
  -> NeutralExpr
  -> Maybe (Tuple InlineState NeutralExpr)
rewriteAppOpt env root selfIdent knownCbs st0 expr@(NeutralExpr syntax) =
  case peel (appSpineHead expr) of
    Var q@(Qualified (Just m) fIdent)
      | not (m == env.modName && fIdent == selfIdent)
      , Just cand <- Map.lookup q env.candidates ->
          rewriteCandidateApp cand
    _ -> case stateSyntaxOpt (rewriteExprOpt env root selfIdent knownCbs) st0 syntax of
      Nothing -> Nothing
      Just (Tuple st1 s1) ->
        let
          e1 = NeutralExpr s1
        in
          case peel (appSpineHead e1) of
            Var q@(Qualified (Just m) fIdent)
              | not (m == env.modName && fIdent == selfIdent)
              , st1.inlines < Budget.inlineLimit
              , Just cand <- Map.lookup q env.candidates ->
                  let
                    Tuple _ args' = collectFlatApps e1
                  in
                    if shouldInlineAtCall env.dicts knownCbs cand args' then
                      let
                        baseLvl = ensureNextLvl root st1.nextLvl
                        inst = instantiateStaged baseLvl cand.fn args'
                        nextLvl = max baseLvl (maxLevel inst + 1)
                      in
                        Just
                          ( Tuple
                              (st1 { inlines = st1.inlines + 1, nextLvl = nextLvl, changed = true })
                              inst
                          )
                    else Just (Tuple st1 e1)
            _ -> Just (Tuple st1 e1)
  where
  rewriteCandidateApp cand =
    let
      Tuple head rawArgs = collectFlatApps expr
      Tuple headChanged (Tuple st1 head') =
        case rewriteExprOpt env root selfIdent knownCbs st0 head of
          Nothing -> Tuple false (Tuple st0 head)
          Just (Tuple s' h') -> Tuple true (Tuple s' h')
      Tuple argsChanged (Tuple st2 args') =
        case stateArrayOpt (rewriteExprOpt env root selfIdent knownCbs) st1 rawArgs of
          Nothing -> Tuple false (Tuple st1 rawArgs)
          Just (Tuple s' as') -> Tuple true (Tuple s' as')
    in
      if st2.inlines < Budget.inlineLimit && shouldInlineAtCall env.dicts knownCbs cand args' then
        let
          baseLvl = ensureNextLvl root st2.nextLvl
          inst = instantiateStaged baseLvl cand.fn args'
          nextLvl = max baseLvl (maxLevel inst + 1)
        in
          Just
            ( Tuple (st2 { inlines = st2.inlines + 1, nextLvl = nextLvl, changed = true })
                inst
            )
      else if headChanged || argsChanged then
        Just
          ( Tuple st2 case NEA.fromArray args' of
              Just ne -> NeutralExpr (App head' ne)
              Nothing -> head'
          )
      else Nothing

passedToCandidate :: InlineEnv -> Level -> NeutralExpr -> Boolean
passedToCandidate env target expr0 = go expr0
  where
  go expr@(NeutralExpr syntax) = case syntax of
    App _ _ -> case peel (appSpineHead expr) of
      Var q@(Qualified (Just _) _)
        | Just cand <- Map.lookup q env.candidates ->
            let
              Tuple head args = collectFlatApps expr
            in
              anyArgMatches cand args || go head || A.any go args
      _ -> syntaxAny go syntax
    other -> syntaxAny go other

  anyArgMatches cand args = loop 0
    where
    len = A.length args
    loop i
      | i >= len = false
      | otherwise = case A.index args i of
          Nothing -> false
          Just a -> (Set.member i cand.calledIndices && isLocal target a) || loop (i + 1)

  isLocal l e = case peel e of
    Local _ actual -> actual == l
    _ -> false

shouldInlineAtCall
  :: StaticDicts -> Set Level -> InlineCandidate -> Array NeutralExpr -> Boolean
shouldInlineAtCall dicts knownCbs cand args =
  ( Set.isEmpty cand.calledIndices && Set.isEmpty cand.dictIndices && cand.isUltraTiny
      && A.length args >= A.length cand.fn.params
  )
    || loop 0
  where
  len = A.length args
  loop i
    | i >= len = false
    | otherwise = case A.index args i of
        Nothing -> false
        Just arg -> matchArg i arg || loop (i + 1)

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
