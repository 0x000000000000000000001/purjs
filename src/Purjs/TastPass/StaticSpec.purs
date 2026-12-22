-- | Static specialization pass on `NeutralExpr` (same-module + cross-module
-- | static record dictionaries).
module Purjs.TastPass.StaticSpec
  ( StaticSpecResult
  , optimize
  ) where

import Prelude

import Data.Map as Map
import Data.Set (Set)
import Data.Set as Set
import Purjs.TastPass.Protocol (smallModule)
import Purjs.TastPass.StaticSpec.NonRecInline (inlineModule)
import Purjs.TastPass.StaticSpec.RecSpec (specializeModule)
import Purjs.TastPass.StaticSpec.Support (StaticDicts, collectStaticDicts)
import PureScript.Backend.Optimizer.Convert (BackendModule)
import PureScript.Backend.Optimizer.CoreFn (Ident)

type StaticSpecResult =
  { module_ :: BackendModule
  , privateNames :: Set Ident
  , changed :: Boolean
  }

optimize :: StaticDicts -> BackendModule -> StaticSpecResult
optimize crossDicts mod
  | not (smallModule mod) = { module_: mod, privateNames: Set.empty, changed: false }
  | otherwise =
      let
        dicts0 = Map.union (collectStaticDicts mod) crossDicts
        recRes = specializeModule dicts0 mod
        mod1 = recRes.result.module_
        dicts1 = if recRes.changed then Map.union (collectStaticDicts mod1) crossDicts else dicts0
        inlRes = inlineModule dicts1 mod1
      in
        { module_: inlRes.module_
        , privateNames: recRes.result.privateNames
        , changed: recRes.changed || inlRes.changed
        }
