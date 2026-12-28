-- | Static specialization pass on `NeutralExpr` (same-module + cross-module
-- | static record dictionaries).
module Purjs.TastPass.StaticSpec
  ( PreparedCross
  , StaticSpecResult
  , optimize
  , optimizePrepared
  , optimizePreparedWithCache
  , optimizePreparedTracked
  , optimizePreparedTrackedWithCache
  , prepareCross
  ) where

import Prelude

import Data.Map (Map)
import Data.Map as Map
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.TastPass.Protocol (smallModule)
import Purjs.TastPass.StaticSpec.NonRecInline
  ( InlineCandidate
  , collectCrossCandidates
  , inlineModulePreparedTracked
  )
import Purjs.TastPass.StaticSpec.RecAnalysis (RecCandidate)
import Purjs.TastPass.StaticSpec.RecSpec
  ( collectCrossRecCandidates
  , specializeModulePreparedTrackedWithCache
  )
import Purjs.TastPass.StaticSpec.Support (StaticDicts, collectStaticDicts)
import PureScript.Backend.Optimizer.Convert (BackendModule)
import PureScript.Backend.Optimizer.CoreFn (Ident, ModuleName, Qualified)

type StaticSpecResult =
  { module_ :: BackendModule
  , privateNames :: Set Ident
  , specCache :: Map String Ident
  , changed :: Boolean
  }

type PreparedCross =
  { crossDicts :: StaticDicts
  , crossRecCands :: Map (Qualified Ident) RecCandidate
  , crossInlCands :: Map (Qualified Ident) InlineCandidate
  }

prepareCross :: ModuleName -> StaticDicts -> PreparedCross
prepareCross modName crossDicts =
  { crossDicts
  , crossRecCands: collectCrossRecCandidates modName crossDicts
  , crossInlCands: collectCrossCandidates modName crossDicts
  }

optimize :: StaticDicts -> BackendModule -> StaticSpecResult
optimize crossDicts mod = optimizePrepared (prepareCross mod.name crossDicts) mod

optimizePrepared :: PreparedCross -> BackendModule -> StaticSpecResult
optimizePrepared prep mod = optimizePreparedWithCache prep Map.empty mod

optimizePreparedWithCache
  :: PreparedCross -> Map String Ident -> BackendModule -> StaticSpecResult
optimizePreparedWithCache prep specCache mod =
  let
    Tuple _ res = optimizePreparedTrackedWithCache prep specCache mod
  in
    res

optimizePreparedTracked :: PreparedCross -> BackendModule -> Tuple (Set Ident) StaticSpecResult
optimizePreparedTracked prep mod = optimizePreparedTrackedWithCache prep Map.empty mod

optimizePreparedTrackedWithCache
  :: PreparedCross -> Map String Ident -> BackendModule -> Tuple (Set Ident) StaticSpecResult
optimizePreparedTrackedWithCache prep specCache mod
  | not (smallModule mod) =
      Tuple Set.empty { module_: mod, privateNames: Set.empty, specCache, changed: false }
  | otherwise =
      let
        dicts0 = Map.union (collectStaticDicts mod) prep.crossDicts
        Tuple recDirty recRes =
          specializeModulePreparedTrackedWithCache dicts0 prep.crossRecCands specCache mod
        mod1 = recRes.result.module_
        dicts1 =
          if recRes.changed then Map.union (collectStaticDicts mod1) prep.crossDicts else dicts0
        Tuple inlDirty inlRes = inlineModulePreparedTracked dicts1 prep.crossInlCands mod1
      in
        Tuple (Set.union recDirty inlDirty)
          { module_: inlRes.module_
          , privateNames: recRes.result.privateNames
          , specCache: recRes.cache
          , changed: recRes.changed || inlRes.changed
          }
