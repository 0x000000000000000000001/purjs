# FFI & Runtime ABI

`purjs` uses the standard PureScript ES module FFI convention: place a `<Module>.js` file beside `<Module>.purs` and export each `foreign import` by its exact PureScript name.

## Writing JavaScript FFI

```purescript
-- src/Crypto.purs
module Crypto (sha256Hex) where

foreign import sha256Hex :: String -> String
```

```js
// src/Crypto.js
import { createHash } from "node:crypto";

export const sha256Hex = (input) =>
  createHash("sha256").update(input).digest("hex");
```

Key calling rules (100% compatible with `purs` and `purs-backend-es`):

- **Curried pure functions:** `a -> b -> c` is `export const f = (a) => (b) => ...`.
- **Uncurried functions (`Data.Function.Uncurried`):** `Fn2 a b c` is `export const f = (a, b) => ...`.
- **Effects (`Effect a`):** a zero-argument thunk `export const eff = () => ...` (or `EffectFn2` for uncurried effects). Effects must be replayable: calling the returned thunk twice must execute the side effect twice.
- **Primitive types:**
  - `Int`: signed 32-bit JS number (`| 0` wrapping semantics).
  - `Number`: IEEE-754 double-precision float (`NaN`, `-0.0`, `±Infinity` preserved).
  - `Boolean`: JS `true` / `false`.
  - `String` / `Char`: standard UTF-16 JS string (including lone surrogates).
  - `Array a`: standard JS `Array`.
  - `Record r`: plain JS object with exact PureScript label keys.

## Runtime ADT ABI

To give V8 hidden classes and JavaScriptCore structures maximally monomorphic shapes, `purjs` uses the same modern representation popularized by `purs-backend-es`:

- **Nullary enum ADTs** (all constructors have arity 0, such as `Ordering`, `Boolean`-like enums, state tags): represented as compact unboxed integers (`0`, `1`, `2`, ...) with `===` equality and jump-table `switch`.
- **Data ADTs** (constructors with fields): plain monomorphic objects with string `tag` and positional `_1`, `_2`, ... properties (e.g. `{ tag: "Just", _1: x }` and singleton `{ tag: "Nothing" }`), NOT ES6 class instances (`new Just(x)`).
- **`newtype`:** completely erased at runtime (zero wrapper overhead).

**Implication for custom `.js` FFI:** never inspect `.value0` or run `x instanceof Just` on an ADT inside `.js` FFI. Instead, pass constructor functions or eliminators from PureScript into your foreign function (for example `lookupImpl :: forall a. a -> (a -> Maybe a) -> ...`). Every official PureScript Registry package follows this contract.

## Contractual SHA-256 FFI intrinsics (zero lock-in)

For hot core Registry modules (`Data.Array`, `Data.Array.ST`, `Data.FunctorWithIndex`, `Data.Foldable`, `Data.FoldableWithIndex`, `Data.Traversable`, `Data.Unfoldable`, `Data.Int`, `Data.Number`, `Data.String.CodeUnits`, `Data.String.CodePoints`, `Data.String.Regex`, `Foreign.Object`, `Effect.Ref`, `Control.Monad.ST.Internal`, `Data.Lazy`, `Record.Unsafe`), `purjs` verifies the exact SHA-256 digest of the `.js` FFI file on disk against its known Registry contract.

- **Exact SHA-256 match:** `purjs` may inline specialized unboxed ES2022+ loops directly at call sites, eliminating closure and intermediate array allocations.
- **Prototype-safe `Foreign.Object` lookups:** when `Foreign.Object` matches its verified Registry contract, both `--dev` and `--release` lower `_lookup`, `_lookupST`, and `member` using `Object.hasOwn(m, k)` rather than `k in m`, preventing `Object.prototype` leakage on `"__proto__"`, `"toString"`, and `"constructor"` while matching `Foreign.Object.ST.peek`.
- **Modified, patched, or forked `.js` file:** the SHA-256 check fails cleanly, and `purjs` automatically falls back to calling your `.js` module verbatim. There is zero lock-in and zero silent miscompilation.

