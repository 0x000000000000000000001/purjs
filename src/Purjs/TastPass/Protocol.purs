-- | Shared protocol for purjs TAST optimization passes: pure `BackendModule`
-- | rewrites that also report any private helper names introduced.
module Purjs.TastPass.Protocol
  ( Result
  , unchanged
  , smallModule
  , scanGroups
  , scanGroupsWithin
  , privateName
  ) where

import Prelude

import Control.Monad.State (State)
import Data.Array as A
import Data.Newtype (unwrap)
import Data.Set (Set)
import Data.Set as Set
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Purjs.Budget as Budget
import Purjs.TastPass.Common.NeutralExpr (bounded)
import PureScript.Backend.Optimizer.Convert (BackendBindingGroup, BackendModule)
import PureScript.Backend.Optimizer.CoreFn (Ident(..))
import PureScript.Backend.Optimizer.Semantics (NeutralExpr)

type Result = { module_ :: BackendModule, privateNames :: Set Ident }

unchanged :: BackendModule -> Result
unchanged mod = { module_: mod, privateNames: Set.empty }

smallModule :: BackendModule -> Boolean
smallModule mod =
  A.length mod.bindings <= Budget.moduleBindings
    && A.all (\group -> A.length group.bindings <= Budget.groupBindings) mod.bindings

scanGroups
  :: forall s
   . (NeutralExpr -> State s NeutralExpr)
  -> BackendModule
  -> State s (Array (BackendBindingGroup Ident NeutralExpr))
scanGroups = scanGroupsWithin (bounded Budget.scanNodes)

scanGroupsWithin
  :: forall s
   . (NeutralExpr -> Boolean)
  -> (NeutralExpr -> State s NeutralExpr)
  -> BackendModule
  -> State s (Array (BackendBindingGroup Ident NeutralExpr))
scanGroupsWithin within scan mod = traverse scanGroup mod.bindings
  where
  scanGroup group = do
    bindings <- traverse scanBinding group.bindings
    pure group { bindings = bindings }

  scanBinding (Tuple name expr) = Tuple name <$> scanExpr expr

  scanExpr expr
    | within expr = scan expr
    | otherwise = pure expr

privateName :: String -> Ident -> Ident
privateName prefix name = Ident (prefix <> unwrap name)
