# Changelog

All notable changes to `purjs` are documented in this file.

## [1.0.0] - 2026-12-23

- Autonomous PureScript-to-ES2022+ JavaScript compiler embedding `mu`, our TAST fork of `purescript-backend-optimizer`, and JIT-oriented ES2022+ codegen, shipping both a standalone native binary (`purjs-native`, compiled to Rust via `purust`) and a byte-identical Node.js host (`bin/purjs.js`).
- Zero `purjs-*` library forks: 100% drop-in compatibility with official PureScript Registry packages, existing `.js` FFI modules, and npm packages across Node.js 20+, Bun, Deno, and browsers.
- Typed ES2022+ runtime ABI: unboxed integer nullary enums, zero-tag singletons for 2-ctor sum types (`Nothing`/`Leaf`/`Nil`), monomorphic `{ tag, _1, ... }` ADTs, erased `newtype`s, exact wrapping 32-bit `Int`, IEEE-754 `Number`, UTF-16 `String`/`Char`, and replayable `Effect`/`ST` semantics.
- General optimization pipeline:
  - TAST passes: `ThunkFusion`, `CountedEndoFusion`, `GenericDeforest` (`Data.Generic.Rep`), cross-module & uncurried `StaticSpec` (`RecSpec` + `NonRecInline` + closed-record `Data.Show`), `EtaLift`, and `Simplify`.
  - Contractual SHA-256-verified FFI intrinsics with transparent fallback (`Data.Array`, `Data.Array.ST`, `Data.Foldable`, `Data.Traversable`, `Data.Argonaut.Core`, `Data.Int`, `Data.String.CodePoints`, `Data.Show`, `Foreign.Object`, `Record.Builder`, `Control.Monad.Rec.Class`).
  - JIT-oriented JsPass pipeline: inter-procedural `EitherUnbox` (`$r` companions + `$runtime.$Left`), `CtorRewrap`, `MaybeDeforest`, `ProductDeforest` (including ternary record scalarization), `TcoRecordOpt`, `ScalarInduction`, `IifeSimplify`, `LoopClean`, `DeadLocal`, and `EffectDirect`.
- Performance (`polypurs`, Apple M4 Pro, Node 24 / V8): `70.25 ms` across 151/151 benchmarks (`0.21x` vs `purs` JS `340.71 ms`, `2.81x` vs C `-O3`, `G/JS = 0.127x`, `34.33 ms` across 148 pure benchmarks vs `38.19 ms` hand-written imperative JS), and `b8x` (2,711 workspace modules, cold + 3 incremental edits) in `9.20 s` release (`4.46 s` incremental) and `4.04 s` `--dev` (`0.59 s` incremental) vs `9.79 s` for `iris` and `48.21 s` for `purs`.
- Full developer workflow: modular ESM (default), `--bundle` / `--bundle-only` with module-scoped external import hoisting, pure PureScript Source Maps v3 (`--source-maps`), `--dev` fast path, `--watch`, `--jobs <n>` parallel workers, sectioned binary incremental cache v2 with early cutoff, `--from-corefn`, `--profile-build`, `--json-errors`, and `purjs init`.
- Verified by `307/307` upstream PureScript passing fixtures (Node + Bun, modular + bundle, Release + `--dev`), `36` official Registry library suites, `b8x` (2,711 modules), `7/7` golden snapshots, `22/22` multi-type codegen/FFI/CLI suites, JS == Native byte-for-byte identity checks, runnable examples (`task-list-api`, `browser-demo`), Nix flake, and CI/CD workflows with build provenance and OIDC Trusted Publishing.
