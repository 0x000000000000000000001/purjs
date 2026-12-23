-- | Shared JS runtime module emitter (`output/runtime.js`) for `Purjs.Printer`.
module Purjs.Printer.Runtime
  ( printRuntime
  ) where

import Prelude

import Data.Array as Array
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.String as String
import Purjs.RuntimeNames as RN

-- | Shared runtime inspired by purescript-iris/compiler-backend/javascript/src/runtime.js.
printRuntime :: Set String -> String
printRuntime helpers =
  let
    need h = Set.isEmpty helpers || Set.member h helpers
    parts = Array.catMaybes
      [ if need RN.bindingHelper then Just runtimeBinding else Nothing
      , if need RN.intDivHelper then Just runtimeIntDiv else Nothing
      , if need RN.intModHelper then Just runtimeIntMod else Nothing
      , if need RN.failHelper then Just runtimeFail else Nothing
      , if need RN.leftClassHelper then Just runtimeLeftClass else Nothing
      ]
  in
    String.joinWith "\n\n" parts <> "\n"

runtimeBinding :: String
runtimeBinding = String.joinWith "\n"
  [ "export function binding(name, initialize) {"
  , "  let state = 0;"
  , "  let value;"
  , "  return () => {"
  , "    if (state === 2) return value;"
  , "    if (state === 1) {"
  , "      throw new ReferenceError(`${name} was needed before it finished initializing`);"
  , "    }"
  , "    state = 1;"
  , "    value = initialize();"
  , "    state = 2;"
  , "    return value;"
  , "  };"
  , "}"
  ]

runtimeIntDiv :: String
runtimeIntDiv = String.joinWith "\n"
  [ "export function intDiv(x, y) {"
  , "  if (y === 0) return 0;"
  , "  return (y > 0 ? Math.floor(x / y) : -Math.floor(x / -y)) | 0;"
  , "}"
  ]

runtimeIntMod :: String
runtimeIntMod = String.joinWith "\n"
  [ "export function intMod(x, y) {"
  , "  if (y === 0) return 0;"
  , "  const yy = Math.abs(y);"
  , "  return (((x % yy) + yy) % yy) | 0;"
  , "}"
  ]

runtimeFail :: String
runtimeFail = String.joinWith "\n"
  [ "export function fail() {"
  , "  throw new Error(\"Failed pattern match\");"
  , "}"
  ]

runtimeLeftClass :: String
runtimeLeftClass = String.joinWith "\n"
  [ "export class $Left {"
  , "  constructor(v) {"
  , "    this.v = v;"
  , "  }"
  , "}"
  ]
