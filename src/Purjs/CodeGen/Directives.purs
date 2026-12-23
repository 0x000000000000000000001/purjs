-- | Purjs-specific PBO inline directives layered over PBO defaults.
-- | PBO's shared defaults mark several stdlib families (`Data.Show.showRecord*`,
-- | `Data.Eq.Generic.*`, `Data.Ord.Generic.*`, `Data.Show.Generic.*`,
-- | `Data.List.*`, `Effect.Exception.try`, etc.) as `never` so dedicated TAST
-- | passes (e.g. `Purjs.TastPass.GenericDeforest`) can lower them in linear
-- | time without blowing up PBO on large Generic/Show record hierarchies.
module Purjs.CodeGen.Directives
  ( loadPurjsDirectives
  , purjsDirectivesHash
  ) where

import Prelude

import Data.Foldable (foldl)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Effect.Aff (Aff)
import Purjs.Build.CacheBin (sha256Utf8)
import PureScript.Backend.Optimizer.App (loadDirectives)
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))
import PureScript.Backend.Optimizer.Directives (parseDirectiveFile)
import PureScript.Backend.Optimizer.Semantics (EvalRef(..), InlineDirectiveMap)

purjsDirectivesHash :: String
purjsDirectivesHash = sha256Utf8 ("purjs-directives-v5\n" <> purjsOverrideDirectives)

loadPurjsDirectives :: Aff InlineDirectiveMap
loadPurjsDirectives = do
  base <- loadDirectives
  let
    cleaned = foldl (flip Map.delete) base directivesToClear
    overrides = (parseDirectiveFile purjsOverrideDirectives).directives
  pure (Map.union overrides cleaned)

q :: String -> String -> EvalRef
q mn id = EvalExtern (Qualified (Just (ModuleName mn)) (Ident id))

-- | Clear Go/PHP-specific `never` pins where JS benefits from PBO inlining.
-- | Keep PBO's default `never` on `Data.{Eq,Ord,Show}.Generic.*` (handled in
-- | linear time by `Purjs.TastPass.GenericDeforest`) and `Data.Show.showRecord*`.
directivesToClear :: Array EvalRef
directivesToClear =
  [ q "Data.Eq" "eqArray"
  , q "Data.Foldable" "foldM"
  , q "Control.Monad.Rec.Class" "monadRecEither"
  , q "Control.Monad.Rec.Class" "monadRecMaybe"
  , q "Control.Monad.Rec.Class" "monadRecIdentity"
  , q "Effect.Exception" "try"
  , q "Data.List" "filter"
  , q "Data.List" "reverse"
  , q "Data.List" "zipWith"
  , q "Data.List.Types" "listMap"
  , q "Data.List.Types" "foldableList"
  , q "Foreign.Object" "filter"
  , q "Foreign.Object" "filterWithKey"
  ]

purjsOverrideDirectives :: String
purjsOverrideDirectives = purjsCoreDirectives <> "\n" <> purjsStdlibDirectives

purjsCoreDirectives :: String
purjsCoreDirectives =
  """
  Control.Semigroupoid.composeFlipped arity=1

  Data.Eq.eqArray arity=1
  """

purjsStdlibDirectives :: String
purjsStdlibDirectives =
  """
  Effect.Ref.new arity=1
  Effect.Ref.modify arity=2
  Effect.Ref.modify_ arity=2
  Effect.Ref.modify' arity=2

  Control.Monad.Rec.Class.tailRecM arity=1

  Data.Map.Internal.lookup arity=1
  Data.Map.Internal.member arity=1
  Data.Map.Internal.insert arity=1
  Data.Map.Internal.insertWith arity=1
  Data.Map.Internal.delete arity=1
  Data.Map.Internal.update arity=1
  Data.Map.Internal.fromFoldable arity=2
  Data.Map.Internal.fromFoldableWith arity=2
  Data.Set.member arity=1
  Data.Set.insert arity=1
  Data.Set.delete arity=1
  Data.Set.fromFoldable arity=2

  Foreign.Object.traversableObject never
  Foreign.Object.traversableWithIndexObject never

  Data.Either.bindEither.bind arity=2
  Data.Either.functorEither.map arity=1
  Data.Bifunctor.lmap arity=2
  Data.Traversable.sequence arity=2
  Data.TraversableWithIndex.traverseWithIndex arity=2
  """
