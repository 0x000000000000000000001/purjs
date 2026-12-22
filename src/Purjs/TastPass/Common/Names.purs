-- | Collision-free prefixes and naming helpers for Purjs.TastPass.
module Purjs.TastPass.Common.Names
  ( freshPrefixFor
  ) where

import Prelude

import Data.Array as A
import Data.Map as Map
import Data.Newtype (unwrap)
import Data.Set as Set
import Data.String as String
import Data.String.Pattern (Pattern(..))
import Data.Tuple (Tuple(..))
import PureScript.Backend.Optimizer.Convert (BackendModule)
import PureScript.Backend.Optimizer.CoreFn (Ident)

-- | Choose a prefix `<family><n>_` that does not collide with any binding,
-- | constructor, or foreign import in `mod`.
freshPrefixFor :: String -> BackendModule -> String
freshPrefixFor family mod = go 0
  where
  base = String.toLower family
  names =
    map (String.toLower <<< unwrap)
      (A.concatMap (map (\(Tuple k _) -> k) <<< _.bindings) mod.bindings)
      <> map String.toLower (A.concatMap (map _.name <<< _.constructors) mod.dataDecls)
      <> map (String.toLower <<< unwrap) (Set.toUnfoldable (Map.keys mod.foreign) :: Array Ident)
  go n =
    let
      prefix = base <> show n <> "_"
    in
      if A.any (String.contains (Pattern prefix)) names then go (n + 1) else prefix
