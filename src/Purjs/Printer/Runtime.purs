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
      , if need RN.fromCodePointArrayHelper then Just runtimeFromCodePointArray else Nothing
      , if need RN.toCodePointArrayHelper then Just runtimeToCodePointArray else Nothing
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
  , "  return y > 0 ? Math.floor(x / y) : -Math.floor(x / -y);"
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

runtimeFromCodePointArray :: String
runtimeFromCodePointArray = String.joinWith "\n"
  [ "export function fromCodePointArray(a) {"
  , "  const l = a.length;"
  , "  if (l === 0) return \"\";"
  , "  if (l === 1) {"
  , "    const c = a[0];"
  , "    return (c & 65535) === c ? String.fromCharCode(c) : String.fromCodePoint(c);"
  , "  }"
  , "  let bmp = true;"
  , "  for (let i = 0; i < l; i = i + 1 | 0) {"
  , "    const c = a[i];"
  , "    if ((c & 65535) !== c) {"
  , "      bmp = false;"
  , "      break;"
  , "    }"
  , "  }"
  , "  if (bmp) {"
  , "    if (l < 4096) return String.fromCharCode(...a);"
  , "    let r = \"\";"
  , "    for (let i = 0; i < l; i = i + 4096) {"
  , "      r = r + String.fromCharCode(...a.slice(i, i + 4096));"
  , "    }"
  , "    return r;"
  , "  }"
  , "  if (l < 4096) return String.fromCodePoint(...a);"
  , "  let r = \"\";"
  , "  for (let i = 0; i < l; i = i + 4096) {"
  , "    r = r + String.fromCodePoint(...a.slice(i, i + 4096));"
  , "  }"
  , "  return r;"
  , "}"
  ]

runtimeToCodePointArray :: String
runtimeToCodePointArray = String.joinWith "\n"
  [ "export function toCodePointArray(s) {"
  , "  const l = s.length;"
  , "  if (l === 0) return [];"
  , "  const r = new Array(l);"
  , "  let i = 0;"
  , "  let k = 0;"
  , "  while (i < l) {"
  , "    const cp = s.codePointAt(i);"
  , "    r[k] = cp;"
  , "    k = k + 1 | 0;"
  , "    i = i + (cp > 65535 ? 2 : 1) | 0;"
  , "  }"
  , "  if (k !== l) r.length = k;"
  , "  return r;"
  , "}"
  ]
