# Testing guide

`purjs` validates correctness, multi-runtime compatibility (Node.js V8 and Bun JSC), host parity (`bin/purjs.js` == `bin/purjs-native`), and performance regressions across six test layers.

## 1. Codegen & compiler unit tests

```bash
npm run test:codegen
```

Runs `tests/codegen/**/*.mjs` covering:

- CLI flags, `--version`, `--help`, mutual-exclusion errors, and `purjs init`
- Multi-type semantics (`Int32`, IEEE-754 `NaN`/`-0.0`/`±Inf`, ADTs, Records, self/mutual TCO, reserved JS identifiers)
- Multi-type optimizations (Records/Tuples TCO scalarization, Refs, `ST`, `tailRecM`, `ArrayLoops`, `Foreign.Object`, `Strings`)
- Contractual SHA-256 FFI fallback when a `.js` file is modified
- `Purjs.TastPass` unit tests and `JsPass` TCO scalarization tests
- `Printer` edge cases (unary negation, arrow object body parens, reserved keys, UTF-16 lone surrogates) and Source Map v3 VLQ encoding
- Incremental cache v2 (warm hits, invalidation, disk restore, `--no-cache` and `--jobs` parity), `--from-corefn`, `--profile-build`, and `--watch`

## 2. Golden snapshots

```bash
npm run test:golden
```

Compares byte-for-byte emitted modular ESM, bundles, and `.js.map` files under `tests/golden/expected/`.

## 3. Upstream PureScript passing suite (`307/307`)

```bash
npm run test:passing
# Or with the native binary (fast, parallel):
node tools/test/run-passing.mjs --bin bin/purjs-native --mode both --runtime both --jobs 6
node tools/test/run-passing.mjs --bin bin/purjs-native --dev --mode modular --runtime node --jobs 6
```

## 4. Official PureScript Registry library suites (`36` packages)

```bash
npm run test:libraries
# Or against both Node.js and Bun with the native binary:
node tools/test/run-library-tests.mjs --bin bin/purjs-native --runtime both
```

Compiles and executes 36 official Registry packages (zero `purjs-*` forks) in Release modular, Release `--bundle-only`, and `--dev` modular modes.

## 5. Release smoke, E2E examples & JS == Native identity

```bash
npm run test:smoke -- --bin bin/purjs-native
node examples/task-list-api/test.mjs --bin bin/purjs-native
node tools/check/check-output-identity.mjs hosts --js bin/purjs.js --native bin/purjs-native --project examples/task-list-api --bundle
```

## 6. Polypurs CI benchmark guardrails

```bash
node tools/test/ci-benchmark-guard.mjs --bin bin/purjs-native --polypurs ../polypurs-purjs
```

Validates `148/148` exact benchmark oracles, `--profile-build` integrity, codegen sentinels, and runner-calibrated compile/runtime caps.

