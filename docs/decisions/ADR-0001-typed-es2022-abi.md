# ADR-0001: Typed ES2022+ Runtime ABI

## Status

Accepted

## Context

Official `purs` emits ES6 classes (`class Just { constructor(value0) { this.value0 = value0; } }`) and uses `instanceof` checks for ADT pattern matching. While convenient for legacy reflection, class constructors and `instanceof` chains inhibit inline caching and heap-object scalar replacement in V8 and JavaScriptCore, and box nullary enums (like `Ordering`) as heap objects.

Meanwhile, `purs-backend-es` (Arista) proved that the PureScript Registry ecosystem is overwhelmingly compatible with plain monomorphic tagged objects (`{ tag, _1, ... }`) because official Registry FFI modules receive PureScript constructors/eliminators rather than inspecting `.value0` directly.

## Decision

`purjs` adopts a typed ES2022+ runtime ABI optimized for V8 hidden classes and JSC structures:

1. **Nullary enum ADTs** (every constructor has 0 fields) compile to raw small integers (`0`, `1`, `2`, ...) with `===` equality and `switch` jump tables.
2. **Data ADTs** compile to plain monomorphic objects `{ tag: "<Ctor>", _1: ..., _2: ... }` with shared singleton constants for nullary constructors in mixed ADTs.
3. **`newtype` wrappers** are completely erased at runtime.
4. **Records** compile to plain JS objects with deterministic key order to preserve monomorphic hidden classes across updates.
5. **Primitives** preserve exact PureScript semantics: wrapping 32-bit `Int` (`| 0` / `Math.imul`), IEEE-754 `Number` (`NaN`, `-0.0`, `±Infinity`), UTF-16 `String`/`Char` (including lone surrogates), and replayable zero-arg `Effect`/`ST` thunks.
6. **Contractual FFI intrinsics** inline unboxed loops only when the on-disk `.js` FFI file matches its expected SHA-256 digest, falling back transparently to the original `.js` module on any modification.

## Consequences

- `307/307` runnable upstream passing tests and `36/36` official PureScript Registry packages pass on both Node.js (V8) and Bun (JSC) with zero library ports.
- Rare legacy custom `.js` FFI modules that directly access `.value0` or `instanceof` must pass constructor or eliminator callbacks from PureScript (documented in [FFI & Runtime ABI](../ffi-contract.md) and [Limitations](../limitations.md)).

