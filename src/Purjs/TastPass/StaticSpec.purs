-- | Static specialization pass on `NeutralExpr` (same-module + cross-module
-- | static record dictionaries).
module Purjs.TastPass.StaticSpec
  ( PreparedCross
  , StaticSpecResult
  , optimize
  , optimizePrepared
  , prepareCross
  ) where

import Prelude

import Data.Map (Map)
import Data.Map as Map
import Data.Set (Set)
import Data.Set as Set
import Purjs.TastPass.Protocol (smallModule)
import Purjs.TastPass.StaticSpec.NonRecInline
  ( InlineCandidate
  , collectCrossCandidates
  , inlineModulePrepared
  )
import Purjs.TastPass.StaticSpec.RecAnalysis (RecCandidate)
import Purjs.TastPass.StaticSpec.RecSpec (collectCrossRecCandidates, specializeModulePrepared)
import Purjs.TastPass.StaticSpec.Support (StaticDicts, collectStaticDicts)
import PureScript.Backend.Optimizer.Convert (BackendModule)
import PureScript.Backend.Optimizer.CoreFn (Ident, ModuleName, Qualified)

type StaticSpecResult =
  { module_ :: BackendModule
  , privateNames :: Set Ident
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
optimizePrepared prep mod
  | not (smallModule mod) = { module_: mod, privateNames: Set.empty, changed: false }
  | otherwise =
      let
        dicts0 = Map.union (collectStaticDicts mod) prep.crossDicts
        recRes = specializeModulePrepared dicts0 prep.crossRecCands mod
        mod1 = recRes.result.module_
        dicts1 =
          if recRes.changed then Map.union (collectStaticDicts mod1) prep.crossDicts else dicts0
        inlRes = inlineModulePrepared dicts1 prep.crossInlCands mod1
      in
        { module_: inlRes.module_
        , privateNames: recRes.result.privateNames
        , changed: recRes.changed || inlRes.changed
        }
