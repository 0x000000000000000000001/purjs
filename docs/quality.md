# Quality record (`v1.0.1`)

This document records the automated verification gates and empirical measurements for `purjs` `v1.0.1`.

## Correctness verification

| Gate | Scope | Verified on |
| --- | --- | --- |
| Upstream PureScript passing suite | `307/307` runnable fixtures (`61` skipped by manifest: JS-specific `.value0`/compiler-internal/unsupported-syntax tests) | Release modular + bundle (Node 24 + Bun 1.4), `--dev` modular (Node 24) |
| Official PureScript Registry libraries | `36` official Registry packages (`prelude`, `aff`, `parallel`, `argonaut`, `profunctor-lenses`, `ordered-collections`, `foreign-object`, `st`, `datetime`, `node-buffer`, `node-path`, etc.) with zero `purjs-*` forks | Release modular + bundle + `--dev` on Node 24 (V8) and Bun 1.4 (JSC) |
| Codegen & compiler unit suite (`npm run test:codegen`) | `22` test cases across `15` suites covering CLI, `init`, multi-type semantics (`Int32`, IEEE-754 `NaN`/`-0.0`/`±Inf`, ADTs, Records, self/mutual TCO, UTF-16 lone surrogates), multi-type optimization regressions (zero-tag 2-ctor ADTs, IIFE flattening, `Ord`/`Map` cross-module specialization, `ScalarInduction`, `TcoRecordOpt` aliasing, `EitherUnbox`, `GenericDeforest`, `CtorRewrap`, `EtaLift`, `Record.Builder` folding, `tailRecM` loop fusion, `Data.String.CodePoints` streaming, `Data.Show` record specialization, ternary record scalarization), contractual SHA-256 FFI fallback (`Data.Argonaut.Core`, `Data.Int`, `Foreign.Object`, `Data.String.CodePoints`, `Data.Show`), `Purjs.TastPass`, `JsPass`, `Printer`, Source Maps v3, incremental cache v2, `--from-corefn`, `--profile-build`, `--watch` | Node 22 & 24, JS host and native binary |
| Golden output snapshots (`npm run test:golden`) | `7` byte-for-byte JS & `.js.map` snapshots across `4` cases (ADTs/enums, TCO/records, FFI/bundle, `--dev`/source-maps) | JS host and native binary |
| Host output identity (`check-output-identity.mjs`) | Byte-for-byte SHA-256 equality between `bin/purjs.js` (Node V8) and `bin/purjs-native` (Rust) across Release, `--bundle`, `--source-maps`, `--dev`, and all projects in `... to JS` | Every example app and benchmark project |
| Real-world scale check (`b8x`) | `2,711` workspace modules (`1,288` reachable from `Test.Main`), verified clean ESM via `esbuild` in both Release and `--dev` | Native binary (`bin/purjs-native`) |
| Runnable examples & E2E | `hello-world`, `hello-ffi`, `npm-ffi`, `browser-demo`, `task-list-api` (HTTP CRUD + restart persistence + `SIGTERM` shutdown in modular, bundle, and `--dev`) | JS host and native binary |

## Benchmark & compile-time guardrails

- **Polypurs runtime suite:** `151/151` benchmarks verified against exact 32-bit integer / JSON fingerprint oracles across 3 independent processes (`70.25 ms` total, `0.21x` vs `purs` JS `340.71 ms`, `2.81x` vs C `-O3`, `G/JS = 0.127x`, `34.33 ms` across the 148-case pure suite vs `38.19 ms` hand-written imperative JS FFI; see [polypurs](https://github.com/0x000000000000000000001/polypurs)).
- **Compile-time parity:** `8/8` projects (`2,671` modules, `3,144` emitted files) verified byte-for-byte identical between `bin/purjs.js` (`85.28 s`) and `bin/purjs-native` (`11.38 s` release, `7.65 s` `--dev`); `b8x` (`2,711` workspace modules, cold + 3 incremental edits) completes in `4.04 s` (`--dev`, `0.59 s` incremental) / `9.20 s` (release, `4.46 s` incremental) vs `9.79 s` for `iris` and `48.21 s` for `purs`.
- **CI benchmark guardrail (`tools/test/ci-benchmark-guard.mjs`):** runs on every pull request and push to `main`/`edge`:
  - Layer 1 (deterministic): compiles `AppWip` (`148` benchmarks) in Release and `--dev`, verifies `--profile-build` integrity, zero rewrite-limit warnings, codegen sentinels, and `148/148` exact oracles.
  - Layer 2 (runner-calibrated): calibrates runner speed against a pure V8 micro-loop and enforces compile-time and runtime anti-explosion caps.
- **Repository hygiene:** `npm run check:conventions`, `npm run check:docs`, `npm run check:shell`, `npm run check:toolchain`, `npm run check:version-sync`, `npm run format:check`, and post-test `git status` cleanliness check.

