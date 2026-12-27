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
      , if need RN.i32SliceToArrayHelper then Just runtimeI32SliceToArray else Nothing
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
  , "  let m = 0;"
  , "  for (let i = 0; i < l; i = i + 1 | 0) {"
  , "    m = m | a[i];"
  , "  }"
  , "  if ((m & 65535) === m) {"
  , "    if (l === 2) return String.fromCharCode(a[0], a[1]);"
  , "    if (l === 3) return String.fromCharCode(a[0], a[1], a[2]);"
  , "    if (l === 4) return String.fromCharCode(a[0], a[1], a[2], a[3]);"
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
  , "  for (; i < l; i = i + 1 | 0) {"
  , "    const c = s.charCodeAt(i);"
  , "    if ((c & 64512) === 55296) break;"
  , "    r[i] = c;"
  , "  }"
  , "  if (i === l) return r;"
  , "  let k = i;"
  , "  for (; i < l; i = i + 1 | 0) {"
  , "    const c = s.charCodeAt(i);"
  , "    if ((c & 64512) === 55296 && (i + 1 | 0) < l) {"
  , "      const c2 = s.charCodeAt(i + 1 | 0);"
  , "      if ((c2 & 64512) === 56320) {"
  , "        r[k] = (((c - 55296) << 10) + (c2 - 56320) + 65536) | 0;"
  , "        k = k + 1 | 0;"
  , "        i = i + 1 | 0;"
  , "        continue;"
  , "      }"
  , "    }"
  , "    r[k] = c;"
  , "    k = k + 1 | 0;"
  , "  }"
  , "  if (k !== l) r.length = k;"
  , "  return r;"
  , "}"
  ]

runtimeI32SliceToArray :: String
runtimeI32SliceToArray = String.joinWith "\n"
  [ "export function i32SliceToArray(a, s, e) {"
  , "  const l = a.length;"
  , "  let lo = s === undefined ? 0 : s < 0 ? l + s : s;"
  , "  let hi = e === undefined ? l : e < 0 ? l + e : e;"
  , "  if (lo < 0) lo = 0;"
  , "  if (hi > l) hi = l;"
  , "  const n = hi - lo;"
  , "  if (n <= 0) return [];"
  , "  const r = new Array(n);"
  , "  let i = 0;"
  , "  const n4 = n - 3 | 0;"
  , "  for (; i < n4; i = i + 4 | 0) {"
  , "    const k = lo + i | 0;"
  , "    r[i] = a[k];"
  , "    r[i + 1 | 0] = a[k + 1 | 0];"
  , "    r[i + 2 | 0] = a[k + 2 | 0];"
  , "    r[i + 3 | 0] = a[k + 3 | 0];"
  , "  }"
  , "  for (; i < n; i = i + 1 | 0) {"
  , "    r[i] = a[lo + i | 0];"
  , "  }"
  , "  return r;"
  , "}"
  ]
