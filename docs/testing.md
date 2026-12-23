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

## 4. Official PureScript Registry libraries: upstream suites (`bin/modtest`) and synthetic smoke

### Complete upstream Registry test suites (`40` packages)

```bash
./bin/modtest --mode both --runtime both
# Target specific packages or shard in CI:
./bin/modtest aff spec arrays parsing --mode both --runtime both
./bin/modtest --list
./bin/modtest --dev --keep-going
```

Shallow-clones official upstream repositories pinned to exact package-set tags in `tools/test/modtest-manifest.json` (zero `purjs-*` forks), compiles each package's complete upstream `src/` + `test/` suite (`Test.Main`, QuickCheck, Spec, Aff, Parsing, Node stdlib, etc.) with `purjs --spago-test --main Test.Main` in Release and `--dev`, and executes them on Node.js (V8) and Bun (JSC).

### Synthetic multi-library smoke suite (`36` packages)

```bash
npm run test:libraries
# Or against both Node.js and Bun with the native binary:
node tools/test/run-library-tests.mjs --bin bin/purjs-native --runtime both
```

Compiles and executes a single synthetic smoke module importing 36 official Registry packages in Release modular, Release `--bundle`, and `--dev` modular modes.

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

