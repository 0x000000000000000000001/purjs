# Changelog

All notable changes to `purjs` are documented in this file.

## [1.1.1] - 2026-12-30

- **Release JS pass soundness fixes (`EitherUnbox`, `ThunkSink`, `ProductDeforest.Ternary`):**
  - `Purjs.JsPass.EitherUnbox`: added `EitherUnbox.CbCheck` mirroring `EitherUnbox.Rewrite` 1-to-1 so candidate unboxed callback parameters are only accepted when every free reference lies in a position guaranteed to be rewritten to an unboxed call or forwarding site, re-stabilized `eligibleRaw` via `pruneEligibleFixedPoint`, preserved block-declared `retAccums` across child-block shadowing (`rwChildBlock`), aligned tail `[const id = rhs, return id]` handling in `ReturnCheck`, and covered `JsLabeled`/`JsSwitch` uniformly.
  - `Purjs.JsPass.ThunkSink`: refactored wrapper unwrapping to a top-down lexically scoped walk filtering shadowed names by rendered JS name (`identToString`) at every `JsArrow`, `JsIf`, `JsWhile`, `JsFor`, `JsForIn`, `JsLabeled`, and `JsSwitch` boundary, with cycle-safe recursive unwrapping and `JsSwitch`/shadowing guards in `ThunkSink.NullarySink` and `ThunkSink.HofInline`.
  - `Purjs.JsPass.ProductDeforest.Ternary`: prevented eager field dereferences on literal `undefined`/`null` ternary branches (such as `MaybeDeforest.ScalarSplit` outputs) and guarded arbitrary `alt` expressions against nullish values, with rendered-name shadowing checks in `ProductDeforest`.
  - Added multi-type Release/dev and AST-level regression suite (`tests/codegen/jspass/release-pass-soundness.mjs`).
- **CI coverage and universal benchmark calibration:**
  - Updated pinned `polypurs` revision to `2a555e33a35a9f1fda2d0891fcea621f0ab001af`, upgraded `tools/test/ci-benchmark-guard.mjs` to consume `polypurs/bin/ci/calibrator.mjs` (interleaved C11 multi-profile probe, emitted code size tracking, unified thresholds, and conditional Pass-2 paired ABBA escalation), and wired 100% README-driven `polypurs-coverage` shards (`core-extra+extended`, `rewrites-0/2`, `rewrites-1/2`) and `readme_manifest.py --check-sync` into `.github/workflows/check.yml`.

## [1.1.0] - 2026-12-30

- **Whole-program `Purlog.Demand` reachability, multi-root pruning, and stale output cleanup:**
  - Integrated `Purlog.Demand` (`purlog` `v0.1.0`) for Release reachability analysis and dead-binding/dead-module pruning across PureScript and JS FFI references (`src/Purjs/Analysis/PurlogDemand.purs`, `src/Purjs/Analysis/PurlogDemand/Facts.purs`).
  - Added `--roots <csv>` (repeatable) for multi-entry reachability and Release `Purlog.Demand` pruning across multiple entrypoints and library roots, wired into build selection and daemon cache keys (`docs/cli.md`, `tests/codegen/cli/multi-roots.mjs`).
  - Added stale output pruning (`syncEmittedModules`) to remove obsolete emitted module directories when modules become unreachable or are deleted.
- **Persistent build daemon (`purjs daemon` / `--daemon` / `--no-daemon`):**
  - Integrated the Unix-socket build daemon (`src/Main/Daemon.{purs,js,rs}`) keeping warm in-memory `mu` workspace snapshots and incremental build state across CLI invocations while preserving byte-identical output with cold builds.
- **Sharing-preserving TAST/AST passes and JS codegen optimizations:**
  - TAST pipeline: sharing-preserving `ScopeWalk`/`Simplify` (`*Opt`) passes, `StaticSpec` worker deduplication, pure dead-branch let sinking, staged dict/effect bind flattening, and expanded `CountedEndoFusion`.
  - Codegen and JsPass pipeline: bundle tree-shaking (`Purjs.Printer.BundleShake`), `Int32Array`/rope lowering, `SwitchLower`, `ThunkSink`, `InlineSmallTop`, `LambdaLift`, `DictCse`, `LetSplit`, closed-record TCO, `arrayBind`/`foldr`/`length-filter` fusion, adjacent `charAt`/`charCodeAt` fusion, `Maybe`/`Ord` deforestation, `Data.Array.ST.Partial` inlining, `fromCodePointArraySlice` streaming, branchless `mod`, and IIFE flattening/hoisting.
- **Soundness, cache, and toolchain alignment:**
  - Aligned `intDiv` and `Foreign.Object.lookup` semantics across `--dev` and Release, emitted `return undefined` after fall-through tail `ST`/`Effect` loops, preserved target binder idents in `floatCommonBranchAbs`, and included Spago/test/package/sources in the `.mu-cache` scope key.
  - Aligned pinned `pbo` (`33a0496daf4d`) and `mu` (`de4211c43499`) toolchain revisions across `tools/check/toolchain.json`, `bootstrap-sources.json`, `flake.nix`, and `.github/workflows/check.yml`.

## [1.0.2] - 2026-12-23

- **Large-corpus public self-compilation stress test:**
  - Added `tools/test/self-compile-corpus.mjs`, compiling the full compiler workspace (`mu` + `backend-optimizer` + `purjs`, 409 JS modules) in Release and `--dev` modes and validating every emitted `index.js` with parallel `node --check`, wired into `.github/workflows/check.yml` (`native-build`) and `.github/workflows/release.yml` (`build-native` on `linux-amd64`).
- **Sanitized external validation gate for CI and releases:**
  - Added `tools/check/private-corpus-gate.mjs` and its unit suite (`tests/codegen/cli/private-corpus-gate.mjs`) with transient `429`/`5xx` polling retries, wired into `.github/workflows/check.yml` (using PR head SHA on internal pull requests), `.github/workflows/release.yml` (blocking `publish-draft`), and `.github/workflows/publish.yml` (`--mode verify`).

## [1.0.1] - 2026-12-23

- **Soundness fixes uncovered by upstream Registry suites (`bin/modtest`) and full compiler builds (`phpurs`, `gopurs`, `b8x`):**
  - `Purjs.CodeGen.ArrayLoops.Sort`: guard non-primitive `Array.prototype.sort` when arrays contain `undefined` (ES2019 skips the comparator for `undefined` elements, fixing `arrays` `UndefinedOr` sorting while keeping primitive sorts zero-overhead).
  - `Purjs.CodeGen.TailBool`: desugar short-circuit `&&` and `||` in recursive tail positions into branches before TCO analysis, preventing stack overflows on long recursive equality/predicate chains (`lists`, `catenable-lists`) in both Release and `--dev`.
  - `Purjs.TastPass.StaticSpec`: prevent `peelStagedFn` from merging `UncurriedAbs` (`Fn2`..`Fn10`) into curried staged lambdas during cross-module inlining (`parsing`).
  - `Purjs.JsAst.Names` (`isCtorHelperName`), `ProductDeforest`, `MaybeDeforest`, `TcoRecordOpt`: restrict `$Ctor` helper recognition to `ProperName` helpers (`$Upper...`) so hoisted lowercase callbacks (`$tf`) are never mistaken for constructors (`phpurs`).
  - `Purjs.JsPass.TcoRecordOpt` (`Shape`): guard loop-exit value reconstruction on opaque ADT/sum-type parameters (`Maybe`, `List`, heterogeneous tagged sums) so entry constructors like `Nothing` or `Nil` are never reconstructed from back-edge shapes (`gopurs`, `Data.List`).
- **Upstream Registry test harness (`bin/modtest`) & CI:**
  - Added `bin/modtest` (`tools/test/modtest-runner.mjs` + `tools/test/modtest-manifest.json`), running 40 complete upstream PureScript Registry test suites pinned to `77.10.1` (zero `purjs-*` forks) in Release and `--dev` across Node and Bun, wired as a 4-shard `upstream-modtest` job in `.github/workflows/check.yml`.
- **Publishing reliability:**
  - Increased npm CDN propagation wait timeout in `.github/workflows/publish.yml` to 600 s.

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
