-- | Shared work bounds and allocation capacities for purjs.
-- | Pass bounds are safety valves, not benchmark tuning knobs.
module Purjs.Budget
  ( typeMemoCapacity
  , defaultRewriteLimit
  ) where

-- | Initial capacity for per-module Mu -> PBO type pointer memoization.
typeMemoCapacity :: Int
typeMemoCapacity = 4096

-- | Default PBO optimizer rewrite limit per top-level binding.
defaultRewriteLimit :: Int
defaultRewriteLimit = 10000
