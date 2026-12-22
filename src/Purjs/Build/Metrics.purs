-- | Measure named build phases and return the measured result.
module Purjs.Build.Metrics (measureWith, measureDetailed) where

import Prelude

import Data.Either (Either(..), either)
import Data.Int as Int
import Effect (Effect)
import Effect.Aff (Aff, attempt, throwError)
import Effect.Class (liftEffect)
import Effect.Console as Console

foreign import now :: Effect Number

measureWith :: forall a. Boolean -> String -> (Unit -> Aff a) -> Aff a
measureWith quiet = measureDetailed quiet true

measureDetailed :: forall a. Boolean -> Boolean -> String -> (Unit -> Aff a) -> Aff a
measureDetailed quiet detailed label action = do
  started <- liftEffect now
  result <- attempt (pure unit >>= action)
  ended <- liftEffect now
  let
    failed = case result of
      Left _ -> true
      Right _ -> false
    status = if failed then " (failed)" else ""
  when (not quiet && (detailed || failed))
    $ liftEffect
    $ Console.error
    $ "[purjs] " <> label <> ": "
        <> show (Int.round (ended - started))
        <> " ms"
        <> status
  either throwError pure result
