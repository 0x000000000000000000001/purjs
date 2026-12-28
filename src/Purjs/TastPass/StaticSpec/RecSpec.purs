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
  , specializeModulePreparedTracked
  , specializeModulePreparedTrackedWithCache
  ) where

import Prelude

import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Foldable (foldl, foldr)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Newtype (unwrap)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.Budget as Budget
import Purjs.TastPass.Common.Freshen (freshenBindersDirect)
import Purjs.TastPass.Common.Names (freshPrefixFor)
import Purjs.TastPass.Common.NeutralExpr (Binder, appSpineHead, bounded, collectFlatApps, peel)
import Purjs.TastPass.Common.Scope (maxLevel, replaceLevelWithExpr)
import Purjs.TastPass.Common.ScopeWalk (mapSyntaxOpt, stateArrayOpt, stateSyntaxOpt)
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
    Tuple _ res = specializeModulePreparedTrackedWithCache dicts crossRecCands initCache mod
  in
    res

specializeModulePreparedTracked
  :: StaticDicts
  -> Map (Qualified Ident) RecCandidate
  -> BackendModule
  -> Tuple (Set Ident) { result :: Result, changed :: Boolean }
specializeModulePreparedTracked dicts crossRecCands mod =
  let
    Tuple dirty res = specializeModulePreparedTrackedWithCache dicts crossRecCands Map.empty mod
  in
    Tuple dirty { result: res.result, changed: res.changed }

specializeModulePreparedTrackedWithCache
  :: StaticDicts
  -> Map (Qualified Ident) RecCandidate
  -> Map String Ident
  -> BackendModule
  -> Tuple (Set Ident) { result :: Result, cache :: Map String Ident, changed :: Boolean }
specializeModulePreparedTrackedWithCache dicts crossRecCands initCache mod =
  let
    recCands = Map.union (collectLocalRecCandidates mod) crossRecCands
  in
    if Map.isEmpty recCands then
      Tuple Set.empty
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
        len = A.length mod.bindings
        addWorkerDirty d wgs =
          foldl (\dr wg -> foldl (\dr' (Tuple wi _) -> Set.insert wi dr') dr wg.bindings) d wgs
        addGroupDecls decl g =
          foldl (\s (Tuple wi _) -> Set.insert wi s) decl g.bindings
        rewriteOneGroup st dirty g =
          let
            beforeLen = A.length st.workers
            ownNames = Set.fromFoldable
              (map (\(Tuple i _) -> Qualified (Just mod.name) i) g.bindings)
            stepBind (Tuple s dr) (Tuple ident expr) =
              case rewriteBindingOpt mod.name prefix dicts recCands ownNames s expr of
                Nothing -> Nothing
                Just (Tuple s' expr') ->
                  Just (Tuple (Tuple s' (Set.insert ident dr)) (Tuple ident expr'))
          in
            case stateArrayOpt stepBind (Tuple st dirty) g.bindings of
              Nothing -> Nothing
              Just (Tuple (Tuple st' d') bs') ->
                let
                  newWorkers = A.drop beforeLen st'.workers
                  d'' = addWorkerDirty d' newWorkers
                  st'' = st' { declared = addGroupDecls st'.declared g }
                in
                  Just (Tuple (Tuple st'' d'') (newWorkers <> [ g { bindings = bs' } ]))
        scan i decl
          | i >= len =
              Tuple Set.empty
                { result: { module_: mod, privateNames: Set.empty }
                , cache: initCache
                , changed: false
                }
          | otherwise = case A.index mod.bindings i of
              Nothing ->
                Tuple Set.empty
                  { result: { module_: mod, privateNames: Set.empty }
                  , cache: initCache
                  , changed: false
                  }
              Just g -> case rewriteOneGroup (st0 { declared = decl }) Set.empty g of
                Nothing -> scan (i + 1) (addGroupDecls decl g)
                Just (Tuple (Tuple st1 d1) grpChunks) ->
                  build (i + 1) st1 d1 (A.slice 0 i mod.bindings <> grpChunks)
        build i st d acc
          | i >= len =
              Tuple d
                { result:
                    { module_: mod { bindings = acc }
                    , privateNames: st.privateNames
                    }
                , cache: st.cache
                , changed: st.changed
                }
          | otherwise = case A.index mod.bindings i of
              Nothing -> build len st d acc
              Just g -> case rewriteOneGroup st d g of
                Nothing -> build (i + 1) (st { declared = addGroupDecls st.declared g }) d
                  (A.snoc acc g)
                Just (Tuple (Tuple st' d') grpChunks) ->
                  build (i + 1) st' d' (acc <> grpChunks)
      in
        scan 0 Set.empty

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

rewriteBindingOpt
  :: ModuleName
  -> String
  -> StaticDicts
  -> Map (Qualified Ident) RecCandidate
  -> Set (Qualified Ident)
  -> SpecState
  -> NeutralExpr
  -> Maybe (Tuple SpecState NeutralExpr)
rewriteBindingOpt modName prefix dicts recCands ownNames st0 expr0 =
  if not (bounded Budget.scanNodes expr0) then Nothing
  else go st0 expr0
  where
  go st e@(NeutralExpr syntax) = case syntax of
    App _ _ -> case peel (appSpineHead e) of
      Var q@(Qualified (Just _) _)
        | not (Set.member q ownNames)
        , Just cand <- Map.lookup q recCands
        , not cand.isUncurried ->
            rewriteCurriedCandidate st e cand
      _ -> case stateSyntaxOpt go st syntax of
        Nothing -> Nothing
        Just (Tuple st1 s1) ->
          let
            e1 = NeutralExpr s1
          in
            case peel (appSpineHead e1) of
              Var q@(Qualified (Just _) _)
                | not (Set.member q ownNames)
                , Just cand <- Map.lookup q recCands
                , not cand.isUncurried ->
                    let
                      Tuple _ args' = collectFlatApps e1
                    in
                      if A.length args' >= A.length cand.fn.params then
                        case trySpecializeCallOpt modName prefix dicts cand args' st1 of
                          Just res -> Just res
                          Nothing -> Just (Tuple st1 e1)
                      else Just (Tuple st1 e1)
              _ -> Just (Tuple st1 e1)
    UncurriedApp head rawArgs -> case peel head of
      Var q@(Qualified (Just _) _)
        | not (Set.member q ownNames)
        , Just cand <- Map.lookup q recCands
        , cand.isUncurried
        , A.length rawArgs == A.length cand.fn.params ->
            rewriteUncurriedCandidate st head rawArgs cand
      _ -> case stateSyntaxOpt go st syntax of
        Nothing -> Nothing
        Just (Tuple st1 s1) -> case s1 of
          UncurriedApp head' args' -> case peel head' of
            Var q@(Qualified (Just _) _)
              | not (Set.member q ownNames)
              , Just cand <- Map.lookup q recCands
              , cand.isUncurried
              , A.length args' == A.length cand.fn.params ->
                  case trySpecializeCallOpt modName prefix dicts cand args' st1 of
                    Just res -> Just res
                    Nothing -> Just (Tuple st1 (NeutralExpr s1))
            _ -> Just (Tuple st1 (NeutralExpr s1))
          _ -> Just (Tuple st1 (NeutralExpr s1))
    other -> case stateSyntaxOpt go st other of
      Nothing -> Nothing
      Just (Tuple st1 s1) -> Just (Tuple st1 (NeutralExpr s1))

  rewriteCurriedCandidate st e cand =
    let
      Tuple head rawArgs = collectFlatApps e
      Tuple headChanged (Tuple st1 head') = case go st head of
        Nothing -> Tuple false (Tuple st head)
        Just (Tuple s' h') -> Tuple true (Tuple s' h')
      Tuple argsChanged (Tuple st2 args') = case stateArrayOpt go st1 rawArgs of
        Nothing -> Tuple false (Tuple st1 rawArgs)
        Just (Tuple s' as') -> Tuple true (Tuple s' as')
    in
      if A.length args' >= A.length cand.fn.params then
        case trySpecializeCallOpt modName prefix dicts cand args' st2 of
          Just res -> Just res
          Nothing ->
            if headChanged || argsChanged then Just (Tuple st2 (rebuildApp false head' args'))
            else Nothing
      else if headChanged || argsChanged then Just (Tuple st2 (rebuildApp false head' args'))
      else Nothing

  rewriteUncurriedCandidate st head rawArgs cand =
    let
      Tuple argsChanged (Tuple st1 args') = case stateArrayOpt go st rawArgs of
        Nothing -> Tuple false (Tuple st rawArgs)
        Just (Tuple s' as') -> Tuple true (Tuple s' as')
    in
      case trySpecializeCallOpt modName prefix dicts cand args' st1 of
        Just res -> Just res
        Nothing ->
          if argsChanged then Just (Tuple st1 (NeutralExpr (UncurriedApp head args')))
          else Nothing

trySpecializeCallOpt
  :: ModuleName
  -> String
  -> StaticDicts
  -> RecCandidate
  -> Array NeutralExpr
  -> SpecState
  -> Maybe (Tuple SpecState NeutralExpr)
trySpecializeCallOpt modName prefix dicts cand args st =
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
    if A.null specPairs || A.null keptIndices then Nothing
    else
      let
        mbKey = cacheKey origQual specPairs
        mbExisting = do
          key <- mbKey
          w <- Map.lookup key st.cache
          if Set.member w st.declared then Just w else Nothing
      in
        case mbExisting of
          Just existingWorker ->
            Just
              ( Tuple (st { changed = true })
                  (callWorker cand.isUncurried modName existingWorker keptIndices k args)
              )
          Nothing ->
            if st.count >= Budget.workerLimit then Nothing
            else
              let
                workerIdent = Ident (prefix <> unwrap cand.ident <> "_" <> show st.count)
                workerExpr = buildWorker modName cand workerIdent specMap keptIndices
                workerGroup = { recursive: true, bindings: [ Tuple workerIdent workerExpr ] }
                st' = st
                  { workers = A.snoc st.workers workerGroup
                  , privateNames = Set.insert workerIdent st.privateNames
                  , count = st.count + 1
                  , cache = case mbKey of
                      Just key -> Map.insert key workerIdent st.cache
                      Nothing -> st.cache
                  , declared = Set.insert workerIdent st.declared
                  , changed = true
                  }
              in
                Just
                  ( Tuple st'
                      (callWorker cand.isUncurried modName workerIdent keptIndices k args)
                  )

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
    Tuple _ subbedBody = applyStaticArgs nextLvl0 cand.fn.params specMap withStageLets
    keptParams = A.mapMaybe (A.index cand.fn.params) keptIndices
    wrapped =
      if cand.isUncurried then NeutralExpr (UncurriedAbs keptParams subbedBody)
      else case NEA.fromArray keptParams of
        Just ne -> NeutralExpr (Abs ne subbedBody)
        Nothing -> subbedBody
    Tuple _ freshWrapped = freshenBindersDirect 0 wrapped
  in
    freshWrapped
  where
  extractStageLet = case _ of
    StageLet b v -> Just (Tuple b v)
    StageAbs _ -> Nothing

applyStaticArgs
  :: Int -> Array Binder -> Map Int NeutralExpr -> NeutralExpr -> Tuple Int NeutralExpr
applyStaticArgs n0 params specMap body0 = foldl step (Tuple n0 body0) (A.mapWithIndex Tuple params)
  where
  step (Tuple n cur) (Tuple idx (Tuple mbId lvl)) = case Map.lookup idx specMap of
    Nothing -> Tuple n cur
    Just arg | isDirectSubArg arg ->
      Tuple n (replaceLevelWithExpr lvl arg cur)
    Just arg ->
      let
        Tuple n' freshArg = freshenBindersDirect n arg
      in
        Tuple n' (NeutralExpr (Let mbId lvl freshArg cur))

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
rewriteSelfCalls isUncurried origMod origIdent callerMod workerIdent keptIndices arity expr0 =
  fromMaybe expr0 (go expr0)
  where
  go expr@(NeutralExpr syntax) = case syntax of
    UncurriedApp head rawArgs | isUncurried -> case peel head of
      Var (Qualified (Just m) i)
        | m == origMod && i == origIdent && A.length rawArgs == arity ->
            let
              args' = map (\a -> fromMaybe a (go a)) rawArgs
            in
              Just (callWorker true callerMod workerIdent keptIndices arity args')
      _ -> map NeutralExpr (mapSyntaxOpt go syntax)
    App _ _ | not isUncurried -> case peel (appSpineHead expr) of
      Var (Qualified (Just m) i) | m == origMod && i == origIdent ->
        let
          Tuple _ rawArgs = collectFlatApps expr
          args' = map (\a -> fromMaybe a (go a)) rawArgs
        in
          if A.length args' >= arity then
            Just (callWorker false callerMod workerIdent keptIndices arity args')
          else
            map NeutralExpr (mapSyntaxOpt go syntax)
      _ -> map NeutralExpr (mapSyntaxOpt go syntax)
    other -> map NeutralExpr (mapSyntaxOpt go other)
