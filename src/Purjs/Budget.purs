-- | Shared work bounds and allocation capacities for purjs.
-- | Pass bounds are safety valves, not benchmark tuning knobs.
module Purjs.Budget
  ( boundedDepth
  , boundedWidth
  , caseOfCaseMaxArms
  , caseOfCaseMaxNodes
  , compositionNodes
  , defaultRewriteLimit
  , endoChainMaxSteps
  , endoMaxArity
  , genericMaxDepth
  , groupBindings
  , inlineBody
  , inlineLimit
  , inputNodes
  , int32MaxFloat
  , letRecLiftMaxParams
  , moduleBindings
  , proofNodes
  , scanNodes
  , simplifyDepth
  , simplifyMaxRounds
  , smallInlineMaxNodes
  , smallInlineMaxUses
  , stateFuel
  , successorNodes
  , typeMemoCapacity
  , watchPollIntervalMs
  , workerLimit
  ) where

-- | Polling interval in milliseconds for foreground `--watch` mode.
watchPollIntervalMs :: Int
watchPollIntervalMs = 150

-- | Initial capacity for per-module Mu -> PBO type pointer memoization.
typeMemoCapacity :: Int
typeMemoCapacity = 4096

-- | Default PBO optimizer rewrite limit per top-level binding.
defaultRewriteLimit :: Int
defaultRewriteLimit = 10000

-- | Binding groups a TAST pass may inspect in a module.
moduleBindings :: Int
moduleBindings = 256

-- | Bindings allowed in a single group.
groupBindings :: Int
groupBindings = 64

-- | Expressions above this size are left untouched by TAST passes.
scanNodes :: Int
scanNodes = 32768

-- | Rewrite steps a TAST pass may take per module.
stateFuel :: Int
stateFuel = 65536

-- | Private copies or workers a TAST pass may create per module.
workerLimit :: Int
workerLimit = 32

-- | Call-site inlines and dict projections allowed per binding in `NonRecInline`.
inlineLimit :: Int
inlineLimit = 256

-- | Nodes inspected while proving a builder, fold, or worker shape.
proofNodes :: Int
proofNodes = 1024

-- | Nodes admitted when inspecting a producer input or static spec arg.
inputNodes :: Int
inputNodes = 128

-- | Nodes admitted when proving a successor chain.
successorNodes :: Int
successorNodes = 512

-- | Nodes admitted when proving a composition.
compositionNodes :: Int
compositionNodes = 512

-- | Bodies admitted by static specialization / cross-module dict projection.
inlineBody :: Int
inlineBody = 4096

-- | Depth and immediate width admitted by the shared `bounded` check.
boundedDepth :: Int
boundedDepth = 256

boundedWidth :: Int
boundedWidth = 64

-- | Maximum signed 32-bit integer as a float (for overflow-free int32 products).
int32MaxFloat :: Number
int32MaxFloat = 2147483647.0

-- | Maximum depth when walking `Data.Generic.Rep` dictionary trees.
genericMaxDepth :: Int
genericMaxDepth = 64

-- | Bounds for counted endomorphism discovery and fusion.
endoMaxArity :: Int
endoMaxArity = 32

endoChainMaxSteps :: Int
endoChainMaxSteps = 16

-- | Maximum parameters for static specialization / inlining.
letRecLiftMaxParams :: Int
letRecLiftMaxParams = 16

-- | Maximum simplification recursion depth and outer fixpoint rounds.
simplifyDepth :: Int
simplifyDepth = 64

simplifyMaxRounds :: Int
simplifyMaxRounds = 3

-- | Bounds for case-of-case commuting in `Purjs.TastPass.Simplify`.
caseOfCaseMaxArms :: Int
caseOfCaseMaxArms = 3

caseOfCaseMaxNodes :: Int
caseOfCaseMaxNodes = 40

-- | Bounds for small pure local lambda inlining in `Purjs.TastPass.Simplify`.
smallInlineMaxUses :: Int
smallInlineMaxUses = 6

smallInlineMaxNodes :: Int
smallInlineMaxNodes = 96
