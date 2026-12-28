-- | Self-recursive static-parameter worker-wrapper specialization.
-- | Specializes both same-module and cross-module self-recursive top-level
-- | bindings (curried `Abs`/`App` and uncurried `UncurriedAbs`/`UncurriedApp`)
-- | on loop-invariant static dictionary, dict-field, pure primitive, closed
-- | record literal, or closed lambda parameters into private worker copies.
module Purjs.TastPass.StaticSpec.RecSpec
  ( collectCrossRecCandidates
  , specializeModule
  , specializeModulePrepared
  , specializeModulePreparedWithCache
  ) where

import Prelude

import Control.Monad.State (State, evalState, get, modify_, runState)
import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Foldable (foldl, foldr)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Newtype (unwrap)
import Data.Set (Set)
import Data.Set as Set
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Purjs.Budget as Budget
import Purjs.TastPass.Common.Freshen (freshenBindersM)
import Purjs.TastPass.Common.Names (freshPrefixFor)
import Purjs.TastPass.Common.NeutralExpr (Binder, bounded, collectFlatApps, peel)
import Purjs.TastPass.Common.Scope (maxLevel, replaceLevelWithExpr)
import Purjs.TastPass.Protocol (Result)
import Purjs.TastPass.StaticSpec.RecAnalysis
  ( RecCandidate
  , analyzeRec
  , cacheKey
  , isPrimOrdApp
  , isRecSpecArg
  )
import Purjs.TastPass.StaticSpec.Support (ParamStage(..), StaticDicts, lookupExportedRec)
import PureScript.Backend.Optimizer.Convert (BackendBindingGroup, BackendModule)
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName, Qualified(..))
import PureScript.Backend.Optimizer.Semantics (NeutralExpr(..))
import PureScript.Backend.Optimizer.Syntax (BackendAccessor(..), BackendSyntax(..))

type SpecState =
  { workers :: Array (BackendBindingGroup Ident NeutralExpr)
  , privateNames :: Set Ident
  , count :: Int
  , cache :: Map String Ident
  , declared :: Set Ident
  , changed :: Boolean
  }

specializeModule
  :: StaticDicts
  -> BackendModule
  -> { result :: Result, changed :: Boolean }
specializeModule dicts mod =
  specializeModulePrepared dicts (collectCrossRecCandidates mod.name dicts) mod

specializeModulePrepared
  :: StaticDicts
  -> Map (Qualified Ident) RecCandidate
  -> BackendModule
  -> { result :: Result, changed :: Boolean }
specializeModulePrepared dicts crossRecCands mod =
  let
    res = specializeModulePreparedWithCache dicts crossRecCands Map.empty mod
  in
    { result: res.result, changed: res.changed }

specializeModulePreparedWithCache
  :: StaticDicts
  -> Map (Qualified Ident) RecCandidate
  -> Map String Ident
  -> BackendModule
  -> { result :: Result, cache :: Map String Ident, changed :: Boolean }
specializeModulePreparedWithCache dicts crossRecCands initCache mod =
  let
    recCands = Map.union (collectLocalRecCandidates mod) crossRecCands
  in
    if Map.isEmpty recCands then
      { result: { module_: mod, privateNames: Set.empty }, cache: initCache, changed: false }
    else
      let
        prefix = freshPrefixFor "__purjs_spec_" mod
        st0 =
          { workers: []
          , privateNames: Set.empty
          , count: 0
          , cache: initCache
          , declared: Set.empty
          , changed: false
          }
        Tuple rewrittenChunks st1 = runState
          (traverse (rewriteGroup mod.name prefix dicts recCands) mod.bindings)
          st0
      in
        { result:
            { module_: mod { bindings = A.concat rewrittenChunks }
            , privateNames: st1.privateNames
            }
        , cache: st1.cache
        , changed: st1.changed
        }

collectLocalRecCandidates :: BackendModule -> Map (Qualified Ident) RecCandidate
collectLocalRecCandidates mod = foldl addGroup Map.empty mod.bindings
  where
  addGroup acc g
    | not g.recursive = acc
    | [ Tuple ident expr ] <- g.bindings =
        case analyzeRec Budget.inlineBody mod.name ident expr of
          Just cand -> Map.insert (Qualified (Just mod.name) ident) cand acc
          Nothing -> acc
    | otherwise = acc

collectCrossRecCandidates :: ModuleName -> StaticDicts -> Map (Qualified Ident) RecCandidate
collectCrossRecCandidates ownMod dicts =
  foldl addEntry Map.empty (Map.toUnfoldable dicts :: Array (Tuple (Qualified Ident) _))
  where
  addEntry acc (Tuple q@(Qualified (Just m) ident) _)
    | m == ownMod = acc
    | Just expr <- lookupExportedRec dicts q
    , Just cand <- analyzeRec 256 m ident expr =
        Map.insert q cand acc
    | otherwise = acc
  addEntry acc _ = acc

rewriteGroup
  :: ModuleName
  -> String
  -> StaticDicts
  -> Map (Qualified Ident) RecCandidate
  -> BackendBindingGroup Ident NeutralExpr
  -> State SpecState (Array (BackendBindingGroup Ident NeutralExpr))
rewriteGroup modName prefix dicts recCands g = do
  before <- get
  let ownNames = Set.fromFoldable (map (\(Tuple i _) -> Qualified (Just modName) i) g.bindings)
  bs <- traverse (rewriteBinding modName prefix dicts recCands ownNames) g.bindings
  after <- get
  let newWorkers = A.drop (A.length before.workers) after.workers
  let groupIdents = Set.fromFoldable (map (\(Tuple i _) -> i) g.bindings)
  modify_ \s -> s { declared = Set.union s.declared groupIdents }
  pure (newWorkers <> [ g { bindings = bs } ])

rewriteBinding
  :: ModuleName
  -> String
  -> StaticDicts
  -> Map (Qualified Ident) RecCandidate
  -> Set (Qualified Ident)
  -> Tuple Ident NeutralExpr
  -> State SpecState (Tuple Ident NeutralExpr)
rewriteBinding modName prefix dicts recCands ownNames (Tuple ident expr) =
  if not (bounded Budget.scanNodes expr) then pure (Tuple ident expr)
  else Tuple ident <$> go expr
  where
  go e@(NeutralExpr syntax) = case syntax of
    App _ _ -> rewriteCurriedApp e
    UncurriedApp head rawArgs -> rewriteUncurriedApp head rawArgs
    other -> NeutralExpr <$> traverse go other

  rewriteCurriedApp e = do
    let Tuple head rawArgs = collectFlatApps e
    head' <- go head
    args' <- traverse go rawArgs
    case peel head' of
      Var q@(Qualified (Just _) _)
        | not (Set.member q ownNames)
        , Just cand <- Map.lookup q recCands
        , not cand.isUncurried
        , A.length args' >= A.length cand.fn.params ->
            trySpecializeCall modName prefix dicts cand args' head'
      _ -> pure (rebuildApp false head' args')

  rewriteUncurriedApp head rawArgs = do
    head' <- go head
    args' <- traverse go rawArgs
    case peel head' of
      Var q@(Qualified (Just _) _)
        | not (Set.member q ownNames)
        , Just cand <- Map.lookup q recCands
        , cand.isUncurried
        , A.length args' == A.length cand.fn.params ->
            trySpecializeCall modName prefix dicts cand args' head'
      _ -> pure (rebuildApp true head' args')

trySpecializeCall
  :: ModuleName
  -> String
  -> StaticDicts
  -> RecCandidate
  -> Array NeutralExpr
  -> NeutralExpr
  -> State SpecState NeutralExpr
trySpecializeCall modName prefix dicts cand args origHead =
  let
    k = A.length cand.fn.params
    specPairs = A.mapMaybe
      ( \idx -> case A.index args idx of
          Just arg | isRecSpecArg dicts arg -> Just (Tuple idx arg)
          _ -> Nothing
      )
      cand.invariantIndices
    specMap = Map.fromFoldable specPairs
    keptIndices = A.filter (\i -> not (Map.member i specMap)) (A.range 0 (k - 1))
    origQual = Qualified (Just cand.originMod) cand.ident
  in
    if A.null specPairs || A.null keptIndices then pure (rebuildApp cand.isUncurried origHead args)
    else do
      st <- get
      let mbKey = cacheKey origQual specPairs
      let
        mbExisting = do
          key <- mbKey
          w <- Map.lookup key st.cache
          if Set.member w st.declared then Just w else Nothing
      case mbExisting of
        Just existingWorker -> do
          modify_ \s -> s { changed = true }
          pure (callWorker cand.isUncurried modName existingWorker keptIndices k args)
        Nothing ->
          if st.count >= Budget.workerLimit then pure (rebuildApp cand.isUncurried origHead args)
          else do
            let workerIdent = Ident (prefix <> unwrap cand.ident <> "_" <> show st.count)
            let workerExpr = buildWorker modName cand workerIdent specMap keptIndices
            let workerGroup = { recursive: true, bindings: [ Tuple workerIdent workerExpr ] }
            modify_ \s -> s
              { workers = A.snoc s.workers workerGroup
              , privateNames = Set.insert workerIdent s.privateNames
              , count = s.count + 1
              , cache = case mbKey of
                  Just key -> Map.insert key workerIdent s.cache
                  Nothing -> s.cache
              , declared = Set.insert workerIdent s.declared
              , changed = true
              }
            pure (callWorker cand.isUncurried modName workerIdent keptIndices k args)

rebuildApp :: Boolean -> NeutralExpr -> Array NeutralExpr -> NeutralExpr
rebuildApp isUncurried head args
  | isUncurried = NeutralExpr (UncurriedApp head args)
  | otherwise = case NEA.fromArray args of
      Just ne -> NeutralExpr (App head ne)
      Nothing -> head

callWorker
  :: Boolean -> ModuleName -> Ident -> Array Int -> Int -> Array NeutralExpr -> NeutralExpr
callWorker isUncurried modName workerIdent keptIndices arity allArgs =
  let
    keptArgs = A.mapMaybe (A.index allArgs) keptIndices
    extraArgs = A.drop arity allArgs
    head = NeutralExpr (Var (Qualified (Just modName) workerIdent))
  in
    if isUncurried then NeutralExpr (UncurriedApp head keptArgs)
    else rebuildApp false head (keptArgs <> extraArgs)

buildWorker
  :: ModuleName
  -> RecCandidate
  -> Ident
  -> Map Int NeutralExpr
  -> Array Int
  -> NeutralExpr
buildWorker callerMod cand workerIdent specMap keptIndices =
  let
    arity = A.length cand.fn.params
    rewrittenBody =
      rewriteSelfCalls cand.isUncurried cand.originMod cand.ident callerMod workerIdent keptIndices
        arity
        cand.fn.body
    stageLets = A.mapMaybe extractStageLet cand.fn.stages
    withStageLets = foldr
      (\(Tuple (Tuple mbId l) v) acc -> NeutralExpr (Let mbId l v acc))
      rewrittenBody
      stageLets
    nextLvl0 = maxLevel withStageLets + 1
    Tuple subbedBody _ = runState (applyStaticArgs cand.fn.params specMap withStageLets) nextLvl0
    keptParams = A.mapMaybe (A.index cand.fn.params) keptIndices
    wrapped =
      if cand.isUncurried then NeutralExpr (UncurriedAbs keptParams subbedBody)
      else case NEA.fromArray keptParams of
        Just ne -> NeutralExpr (Abs ne subbedBody)
        Nothing -> subbedBody
  in
    evalState (freshenBindersM wrapped) 0
  where
  extractStageLet = case _ of
    StageLet b v -> Just (Tuple b v)
    StageAbs _ -> Nothing

applyStaticArgs
  :: Array Binder -> Map Int NeutralExpr -> NeutralExpr -> State Int NeutralExpr
applyStaticArgs params specMap body0 = foldl step (pure body0) (A.mapWithIndex Tuple params)
  where
  step accM (Tuple idx (Tuple mbId lvl)) = do
    cur <- accM
    case Map.lookup idx specMap of
      Nothing -> pure cur
      Just arg | isDirectSubArg arg ->
        pure (replaceLevelWithExpr lvl arg cur)
      Just arg -> do
        freshArg <- freshenBindersM arg
        pure (NeutralExpr (Let mbId lvl freshArg cur))

  isDirectSubArg arg = case peel arg of
    Var _ -> true
    Accessor target (GetProp _) | Var _ <- peel target -> true
    _ -> isPrimOrdApp arg

rewriteSelfCalls
  :: Boolean
  -> ModuleName
  -> Ident
  -> ModuleName
  -> Ident
  -> Array Int
  -> Int
  -> NeutralExpr
  -> NeutralExpr
rewriteSelfCalls isUncurried origMod origIdent callerMod workerIdent keptIndices arity = go
  where
  go expr@(NeutralExpr syntax) = case syntax of
    UncurriedApp head rawArgs | isUncurried ->
      let
        head' = go head
        args' = map go rawArgs
      in
        case peel head' of
          Var (Qualified (Just m) i)
            | m == origMod && i == origIdent && A.length args' == arity ->
                callWorker true callerMod workerIdent keptIndices arity args'
          _ -> NeutralExpr (UncurriedApp head' args')
    App _ _ | not isUncurried ->
      let
        Tuple head rawArgs = collectFlatApps expr
        head' = go head
        args' = map go rawArgs
      in
        case peel head' of
          Var (Qualified (Just m) i)
            | m == origMod && i == origIdent && A.length args' >= arity ->
                callWorker false callerMod workerIdent keptIndices arity args'
          _ -> rebuildApp false head' args'
    other -> NeutralExpr (map go other)
