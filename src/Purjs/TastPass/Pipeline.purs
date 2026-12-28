-- | Release-mode typed-AST (`BackendModule -> BackendModule`) optimization
-- | pipeline for purjs:
-- | 1. `ThunkFusion`: fuses closed immediately forced thunk chains into TCO loops.
-- | 2. `CountedEndoFusion`: fuses closed counted endomorphism chains into TCO loops.
-- | 3. `StaticSpec` + `Simplify` fixpoint (same-module + cross-module static
-- |    dictionaries, self-recursive specialization, CPS/HOF inlining, record &
-- |    constructor deforestation, case-of-case).
module Purjs.TastPass.Pipeline
  ( PipelineResult
  , optimizeModule
  ) where

import Prelude

import Data.Map (Map)
import Data.Map as Map
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.Foreign.PureFfi (PureFfiMap)
import Purjs.TastPass.CountedEndoFusion as CountedEndoFusion
import Purjs.TastPass.GenericDeforest as GenericDeforest
import Purjs.TastPass.Simplify as Simplify
import Purjs.TastPass.Simplify.Rules (moduleNeedsPreSimplify)
import Purjs.TastPass.StaticSpec as StaticSpec
import Purjs.TastPass.StaticSpec.Support (StaticDicts, collectExportedStaticDicts)
import Purjs.TastPass.ThunkFusion as ThunkFusion
import PureScript.Backend.Optimizer.Convert (BackendModule)
import PureScript.Backend.Optimizer.CoreFn (Ident, Qualified)

type PipelineResult =
  { module_ :: BackendModule
  , privateNames :: Set Ident
  , exportedDicts :: StaticDicts
  }

optimizeModule
  :: PureFfiMap -> Map (Qualified Ident) Int -> StaticDicts -> BackendModule -> PipelineResult
optimizeModule pureFfi pureArities crossDicts mod0 =
  let
    r1 = ThunkFusion.optimize mod0
    r2 = CountedEndoFusion.optimize r1.module_
    mGen = GenericDeforest.optimize r2.module_
    Tuple (Tuple arities0 clean0) m2 =
      if moduleNeedsPreSimplify pureFfi mGen then
        Simplify.optimizeTracked pureFfi pureArities Map.empty Set.empty mGen
      else Tuple (Tuple Map.empty Set.empty) mGen
    r3 = runStaticFixpoint 6 pureFfi pureArities (StaticSpec.prepareCross m2.name crossDicts)
      Map.empty
      arities0
      clean0
      m2
      (Set.union r1.privateNames r2.privateNames)
    exportedDicts = collectExportedStaticDicts r3.privateNames r3.module_
  in
    { module_: r3.module_
    , privateNames: r3.privateNames
    , exportedDicts
    }

runStaticFixpoint
  :: Int
  -> PureFfiMap
  -> Map (Qualified Ident) Int
  -> StaticSpec.PreparedCross
  -> Map String Ident
  -> Map (Qualified Ident) Int
  -> Set Ident
  -> BackendModule
  -> Set Ident
  -> { module_ :: BackendModule, privateNames :: Set Ident }
runStaticFixpoint remaining pureFfi pureArities prep specCache prevArities clean0 mod privs
  | remaining <= 0 = { module_: mod, privateNames: privs }
  | otherwise =
      let
        Tuple dirtyBindings specRes =
          StaticSpec.optimizePreparedTrackedWithCache prep specCache mod
        privs' = Set.union privs specRes.privateNames
      in
        if not specRes.changed then
          { module_: specRes.module_, privateNames: privs' }
        else
          let
            cleanNext = Set.difference clean0 dirtyBindings
            Tuple (Tuple arities1 clean1) simplified =
              Simplify.optimizeTracked pureFfi pureArities prevArities cleanNext specRes.module_
          in
            runStaticFixpoint (remaining - 1) pureFfi pureArities prep specRes.specCache
              arities1
              clean1
              simplified
              privs'
