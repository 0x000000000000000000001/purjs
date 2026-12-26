-- | Measure named build phases and return the measured result.
module Purjs.Build.Metrics
  ( now
  , measureWith
  , measureDetailed
  , measureWithEffect
  , measureDetailedEffect
  ) where

import Prelude

import Data.Either (Either(..), either)
import Data.Int as Int
import Effect (Effect)
import Effect.Aff (Aff, attempt, throwError)
import Effect.Class (liftEffect)
import Effect.Console as Console
import Effect.Exception as Exception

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

measureWithEffect
  :: forall a. Boolean -> String -> (Unit -> Effect (Either String a)) -> Effect (Either String a)
measureWithEffect quiet = measureDetailedEffect quiet true

measureDetailedEffect
  :: forall a
   . Boolean
  -> Boolean
  -> String
  -> (Unit -> Effect (Either String a))
  -> Effect (Either String a)
measureDetailedEffect quiet detailed label action = do
  started <- now
  result <- Exception.try (action unit)
  ended <- now
  let
    failed = case result of
      Left _ -> true
      Right (Left _) -> true
      Right (Right _) -> false
    status = if failed then " (failed)" else ""
  when (not quiet && (detailed || failed))
    $ Console.error
    $ "[purjs] " <> label <> ": "
        <> show (Int.round (ended - started))
        <> " ms"
        <> status
  case result of
    Left err -> Exception.throwException err
    Right val -> pure val
