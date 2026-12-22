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

import Data.Set (Set)
import Data.Set as Set
import Purjs.Foreign.PureFfi (PureFfiMap)
import Purjs.TastPass.CountedEndoFusion as CountedEndoFusion
import Purjs.TastPass.Simplify as Simplify
import Purjs.TastPass.Simplify.Rules (moduleNeedsPreSimplify)
import Purjs.TastPass.StaticSpec as StaticSpec
import Purjs.TastPass.StaticSpec.Support (StaticDicts, collectExportedStaticDicts)
import Purjs.TastPass.ThunkFusion as ThunkFusion
import PureScript.Backend.Optimizer.Convert (BackendModule)
import PureScript.Backend.Optimizer.CoreFn (Ident)

type PipelineResult =
  { module_ :: BackendModule
  , privateNames :: Set Ident
  , exportedDicts :: StaticDicts
  }

optimizeModule :: PureFfiMap -> StaticDicts -> BackendModule -> PipelineResult
optimizeModule pureFfi crossDicts mod0 =
  let
    r1 = ThunkFusion.optimize mod0
    r2 = CountedEndoFusion.optimize r1.module_
    m2 =
      if moduleNeedsPreSimplify pureFfi r2.module_ then Simplify.optimize pureFfi r2.module_
      else r2.module_
    r3 = runStaticFixpoint 6 pureFfi crossDicts m2 (Set.union r1.privateNames r2.privateNames)
    exportedDicts = collectExportedStaticDicts r3.privateNames r3.module_
  in
    { module_: r3.module_
    , privateNames: r3.privateNames
    , exportedDicts
    }

runStaticFixpoint
  :: Int
  -> PureFfiMap
  -> StaticDicts
  -> BackendModule
  -> Set Ident
  -> { module_ :: BackendModule, privateNames :: Set Ident }
runStaticFixpoint remaining pureFfi crossDicts mod privs
  | remaining <= 0 = { module_: mod, privateNames: privs }
  | otherwise =
      let
        specRes = StaticSpec.optimize crossDicts mod
        privs' = Set.union privs specRes.privateNames
      in
        if not specRes.changed then
          { module_: specRes.module_, privateNames: privs' }
        else
          let
            simplified = Simplify.optimize pureFfi specRes.module_
          in
            runStaticFixpoint (remaining - 1) pureFfi crossDicts simplified privs'
