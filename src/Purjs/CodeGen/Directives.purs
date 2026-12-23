-- | Purjs-specific PBO inline directives layered over PBO defaults.
-- | PBO's shared defaults mark several stdlib families (`Data.Show.showRecord*`,
-- | `Data.Eq.Generic.*`, `Data.Ord.Generic.*`, `Data.Show.Generic.*`,
-- | `Data.List.*`, `Effect.Exception.try`, etc.) as `never` so static AOT
-- | backends can match them in dedicated TAST passes. Purjs restores direct
-- | inlining where PBO eliminates intermediate Generic/Record/Ref allocations.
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
purjsDirectivesHash = sha256Utf8 ("purjs-directives-v3\n" <> purjsOverrideDirectives)

loadPurjsDirectives :: Aff InlineDirectiveMap
loadPurjsDirectives = do
  base <- loadDirectives
  let
    cleaned = foldl (flip Map.delete) base directivesToClear
    overrides = (parseDirectiveFile purjsOverrideDirectives).directives
  pure (Map.union overrides cleaned)

q :: String -> String -> EvalRef
q mn id = EvalExtern (Qualified (Just (ModuleName mn)) (Ident id))

-- | Clear Go/PHP-specific `never` pins so PBO optimizes these normally for JS.
directivesToClear :: Array EvalRef
directivesToClear =
  [ q "Data.Eq" "eqArray"
  , q "Data.Eq.Generic" "genericEq"
  , q "Data.Eq.Generic" "genericEqSum"
  , q "Data.Eq.Generic" "genericEqConstructor"
  , q "Data.Eq.Generic" "genericEqProduct"
  , q "Data.Eq.Generic" "genericEqArgument"
  , q "Data.Eq.Generic" "genericEqNoArguments"
  , q "Data.Ord.Generic" "genericCompare"
  , q "Data.Ord.Generic" "genericOrdSum"
  , q "Data.Ord.Generic" "genericOrdConstructor"
  , q "Data.Ord.Generic" "genericOrdProduct"
  , q "Data.Ord.Generic" "genericOrdArgument"
  , q "Data.Ord.Generic" "genericOrdNoArguments"
  , q "Data.Show.Generic" "genericShow"
  , q "Data.Show.Generic" "genericShowSum"
  , q "Data.Show.Generic" "genericShowConstructor"
  , q "Data.Show.Generic" "genericShowArgsProduct"
  , q "Data.Show.Generic" "genericShowArgsArgument"
  , q "Data.Show.Generic" "genericShowArgsNoArguments"
  , q "Data.Show" "showRecord"
  , q "Data.Show" "showRecordFieldsCons"
  , q "Data.Show" "showRecordFieldsConsNil"
  , q "Data.Show" "showRecordFieldsNil"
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
purjsOverrideDirectives = purjsGenericDirectives <> "\n" <> purjsStdlibDirectives

purjsGenericDirectives :: String
purjsGenericDirectives =
  """
  Control.Semigroupoid.composeFlipped arity=1

  Data.Eq.eqArray arity=1

  Data.Eq.Generic.genericEq arity=1
  Data.Eq.Generic.genericEq' arity=1
  Data.Eq.Generic.genericEqSum.genericEq' arity=2
  Data.Eq.Generic.genericEqProduct.genericEq' arity=2
  Data.Eq.Generic.genericEqConstructor.genericEq' arity=1
  Data.Eq.Generic.genericEqArgument.genericEq' arity=1
  Data.Eq.Generic.genericEqNoArguments.genericEq' always

  Data.Ord.Generic.genericCompare arity=1
  Data.Ord.Generic.genericCompare' arity=1
  Data.Ord.Generic.genericOrdSum.genericCompare' arity=2
  Data.Ord.Generic.genericOrdProduct.genericCompare' arity=2
  Data.Ord.Generic.genericOrdConstructor.genericCompare' arity=1
  Data.Ord.Generic.genericOrdArgument.genericCompare' arity=1
  Data.Ord.Generic.genericOrdNoArguments.genericCompare' always

  Data.Show.Generic.genericShow arity=1
  Data.Show.Generic.genericShow' arity=1
  Data.Show.Generic.genericShowArgs arity=1
  Data.Show.Generic.genericShowSum.genericShow' arity=2
  Data.Show.Generic.genericShowConstructor.genericShow' arity=2
  Data.Show.Generic.genericShowArgsProduct.genericShowArgs arity=2
  Data.Show.Generic.genericShowArgsArgument.genericShowArgs arity=1
  Data.Show.Generic.genericShowArgsNoArguments.genericShowArgs always

  Data.Show.showRecord arity=3
  Data.Show.showRecordFieldsConsNil arity=2
  Data.Show.showRecordFieldsCons arity=3
  Data.Show.showRecordFieldsNil.showRecordFields arity=2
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
