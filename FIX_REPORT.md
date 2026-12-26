# purjs Fix Report (`blitz-fix/purjs`)

Worktree: `/Users/0x1/Documents/htdocs/blitz-24h/fix-purjs`
Branch: `blitz-fix/purjs` (base `a18b146`)
Sibling FFI patches: none (`purjs` compiles official PureScript Registry packages directly with zero `purjs-*` forks).

## Commits on `blitz-fix/purjs`

1. `b04bb9d` `fix(tast): preserve target binder ident in floatCommonBranchAbs (RC-S1)`
2. `0150f5c` `fix(jspass): emit return undefined after fall-through tail ST/Effect loops`
3. `fc048c1` `fix(cache): include spago/test/package/sources in .mu-cache scope key`
4. `c051a66` `fix(semantics): align intDiv (RC-J1) and Foreign.Object lookup (RC-J2) across dev and release`
5. `cbda781` `perf(codegen): inline Data.Array.ST.Partial and deforest expression-position Ord min/max`
6. `8c50fd4` `perf(jspass): fuse charAt+charCodeAt, deforest Maybe if/else, inline single-use local loops`
7. `0b2e51c` `perf(jspass): deforest Ord IIFEs in JsFor/JsLet/JsIf headers and fuse adjacent charAt+charCodeAt`

---

## 1. `[P0]` `RC-S1`: Unbound Variable in `Simplify.floatCommonBranchAbs`

- **Commit:** `b04bb9d`
- **Files:** `src/Purjs/TastPass/Simplify.purs`, `tests/codegen/tast/tast-passes.mjs`
- **Before (empirical repro):**
  - Single-module `findings/purjs/runtime-crash-5fb601f7/`: official `purs` 0.15.15 JS printed `[32]`; `purjs --dev` printed `[32]`; `purjs --release` crashed at runtime with `ReferenceError: f is not defined`.
  - 3-module MTL `findings/purjs/runtime-crash-b1542645/`: official `purs` 0.15.15 JS printed `R:[13]:13`; `purjs --dev` printed `R:[13]:13`; `purjs --release` crashed with `ReferenceError: x is not defined`.
- **Root cause:**
  `floatCommonBranchAbs` floated a shared outer lambda binder `(mbId, level)` from all arms of a `Branch` and called `renameLevel oldL newL body` on each arm. `renameLevel` updated only the `Level`, leaving each arm's `Local oldMbId newL` carrying its old `Maybe Ident`. Because `Purjs.CodeGen` renders `Local` references using both `Maybe Ident` and `Level`, arms whose parameter had a different source name (e.g. `f` vs `x`, or `_` vs `a`) emitted references to an unbound JS identifier. Auditing every `renameLevel` call in `src/Purjs/TastPass/` showed the same latent bug in `stepApp` (`Let`) and `stepLet` (`Let`).
- **Fix:**
  Replaced all three `renameLevel` calls in `src/Purjs/TastPass/Simplify.purs` (`floatCommonBranchAbs`, `stepApp`, `stepLet`) with `renameLevelWithIdent` so the substituted `Local` references always carry the target binder's `Maybe Ident`.
- **After:**
  Both `runtime-crash-5fb601f7` (`[32]`) and `runtime-crash-b1542645` (`R:[13]:13`) compile cleanly and match official `purs` JS in both `--dev` and `--release`.
- **Regression test:**
  `tests/codegen/tast/tast-passes.mjs`: covers the 10-line single-module repro, the 3-module MTL repro, and multi-type arms (`Int`, `Number` with `NaN`/`-0.0`, `String`, `Boolean`, `Record`, ADT, `newtype`, and multi-argument lambdas).

---

## 2. `[P0]` Missing `return undefined;` After Tail-Position `ST.for` / `ST.while` / `ST.foreach`

- **Commit:** `0150f5c`
- **Files:** `src/Purjs/JsPass/IifeSimplify/BetaReduce.purs`, `src/Purjs/JsPass/IifeSimplify.purs`, `tests/codegen/jspass/adt-iife-ord-optimizations.mjs`
- **Before (empirical repro):**
  In `purs-symfony-routing` (`src/Symfony/Routing/Encoding.purs`, `emitPair` and `emitStaticSegment`) with the manual `pure unit` workarounds removed, `purjs --release` flattened a tail-position IIFE ending in a `for (...) { ... }` loop inside a `case` branch without appending `return undefined;`. When the loop finished, execution fell through past the `if` branch straight into `$runtime.fail()`, crashing with `Pattern match failed` on valid input.
- **Root cause:**
  `CodeGen` lowers tail `ST.for`, `ST.while`, `ST.foreach`, `Effect.forE`, `Effect.whileE`, `Effect.foreachE`, and `Effect.untilE` inside a `Unit`-returning thunk/IIFE whose body ends with a loop statement (relying on JS functions implicitly returning `undefined`). When `IifeSimplify` (`BetaReduce.rewriteReturns`, `flattenReturnStep`, and `inlineTailLocalCalls`) inlined that IIFE body into an outer `if` branch followed by `$runtime.fail()`, no `return undefined;` was emitted at the fall-through exit.
- **Fix:**
  Added `ensureReturn` and `cannotFallThrough` in `Purjs.JsPass.IifeSimplify.BetaReduce` (recognizing `JsReturn`, `$runtime.fail()`, exhaustive `if/else` where both arms cannot fall through, and `while (true)` without unlabeled `break`, while appending `return undefined;` after loops that can exit normally such as `for`, `while (cond)`, and `Effect.untilE` with `break`). Applied `ensureReturn` across `BetaReduce.rewriteReturns`, `IifeSimplify.flattenReturnStep`, and `InlineLocal.inlineTailLocalCalls`.
- **Generated code inspection (`purs-symfony-routing` `Symfony.Routing.Encoding/index.js` without manual `pure unit`):**
  ```js
  for (let i = 0, $end = ...; i < $end; i = i + 1 | 0) {
    ...
  }
  return undefined;
  ```
- **After:**
  `purs-symfony-routing` with manual `pure unit` workarounds removed compiles in `--release` and passes `TEST_SUITE passed=363/363 failed=0 digest=433398141`.
- **Regression test:**
  `tests/codegen/jspass/adt-iife-ord-optimizations.mjs`: tests tail-position `ST.for`, `ST.while`, `ST.foreach`, `Effect.forE`, `Effect.whileE`, `Effect.foreachE`, `Effect.untilE`, and non-tail ST loops inside multi-arm `case` expressions across `--release`, `--bundle`, and `--dev`.

---

## 3. `[P1]` `.mu-cache` Stale Scope Key Between `--spago` and `--spago-test`

- **Commit:** `fc048c1`
- **Files:** `src/Purjs/Frontend/Scope.purs`, `src/Purjs/Frontend/Compile.purs`, `src/Purjs/Frontend/DevCompile.purs`, `tests/codegen/cli/dx-and-cache.mjs`
- **Before (empirical repro):**
  On `purs-toml` (copied to `/tmp/purjs-repro-cache`), running `purjs --spago --main Test.Main --output build/test` compiled 300 modules, wrote `prune-scope.txt = "Test.Main"`, and failed with `Module not found: Test.Main`. Running `purjs --spago --spago-test --main Test.Main --output build/test` immediately afterward matched `prune-scope.txt == "Test.Main"` (`samePruneScope = true`), restored the stale fast-scope snapshot (`0 compiled, 300 cached`), and failed again with `Module not found: Test.Main` in both `--release` and `--dev` until `--force` or manual deletion of `.mu-cache`.
- **Root cause:**
  `ScopePaths` used bare `mainMod` as `prune-scope.txt` without encoding `--spago`, `--spago-test`, `--package`, or `--sources`, and wrote `prune-scope.txt` / `spago-fast-v1.json` even when the requested `--main` module was absent from the compiled module graph.
- **Fix:**
  1. Split `ScopePaths` into `mainRoot` (for reachability BFS) and `scopeKey` (`v2|main=...|spago=...|test=...|pkg=...|src=...`).
  2. Added `syncFastScopeEffect` (shared by `Compile.purs` and `DevCompile.purs`) so when `mainRoot` is missing from `res.moduleEntries`, `prune-scope.txt` is cleared and `spago-fast-v1.json` is not saved.
- **After:**
  Running `--spago --main Test.Main` (expected failure) followed by `--spago --spago-test --main Test.Main` on the same workspace without `--force` succeeds in both `--release` and `--dev`, passing `purs-toml unit suite: 94 / 94 passed`.
- **Regression test:**
  `tests/codegen/cli/dx-and-cache.mjs`: directly toggles `--spago` <-> `--spago-test` and missing-main recovery on the same workspace without `--force` in both `--release` and `--dev`.

---

## 4. `[P2]` `RC-J1` (`intDiv` Int32 Overflow) and `RC-J2` (`Foreign.Object.lookup "__proto__"`)

- **Commit:** `c051a66`
- **Files:** `src/Purjs/Printer/Runtime.purs`, `src/Purjs/CodeGen/DevDirect.purs`, `src/Purjs/CodeGen/DevDirect/Case.purs`, `src/Main/Generate/DevStream.purs`, `src/Purjs/CodeGen/ContractIntrinsics.purs`, `src/Purjs/CodeGen/Convert.purs`, `src/Purjs/Foreign/Contracts.purs`, `docs/ffi-contract.md`, `tests/codegen/codegen/multi-type-optimizations.mjs`, `tests/codegen/ffi/pure-ffi-and-json-contracts.mjs`
- **Before (empirical repro):**
  - `RC-J1` (`findings/purjs/output-mismatch-8a7cfd5f/`, `div (-2147483648) (-1)`): official `purs` JS and `purjs --dev` printed `2147483648|0`; `purjs --release` printed `-2147483648|0` (truncated by trailing `| 0` in `$runtime.intDiv`).
  - `RC-J2` (`findings/purjs/output-mismatch-55456569/`, `Foreign.Object.lookup "__proto__"`): `purjs --release` returned `Nothing` (enforcing `Object.hasOwn` per `docs/ffi-contract.md` and `tests/codegen/ffi/pure-ffi-and-json-contracts.mjs`), whereas `purjs --dev` bypassed the contract and called upstream `foreign.js`'s `k in m`, returning `Just [object Object]`.
- **Root cause:**
  - `RC-J1`: `runtimeIntDiv` in `src/Purjs/Printer/Runtime.purs` wrapped `Math.floor(x / y)` in `| 0`, diverging from official `Data.EuclideanRing/foreign.js`, `purjs --dev`, and PBO constant folding on `div (-2147483648) (-1)`.
  - `RC-J2`: `Foreign.Object`'s prototype-safe `Object.hasOwn` semantics (already tested and required in `tests/codegen/ffi/pure-ffi-and-json-contracts.mjs` for `"toString"`, `"constructor"`, and `"__proto__"`) were only applied in `--release`, not in `--dev` (`DevDirect` / `DevStream`), and `_lookupST` / `member` in `--release` had minor contract-gate inconsistencies.
- **Fix:**
  - `RC-J1`: Removed trailing `| 0` from `runtimeIntDiv` in `src/Purjs/Printer/Runtime.purs`.
  - `RC-J2`: Aligned `--dev` (`DevDirect` + `DevStream`, bumping `devStampValue` to `"dev-direct-v2\n"`) and `--release` (`ContractIntrinsics` + `Convert.purs`, including `_lookupST` and contract-gating `member`) so both profiles consistently use `Object.hasOwn(m, k)` whenever `Foreign.Object`'s `foreign.js` matches its verified Registry SHA-256 contract (falling back cleanly to custom `foreign.js` when patched). Documented the dev/release contract parity in `docs/ffi-contract.md`.
- **After:**
  - `output-mismatch-8a7cfd5f`: `2147483648|0` in official `purs`, `--dev`, and `--release`.
  - `output-mismatch-55456569`: `Nothing` in both `--dev` and `--release` (matching `docs/ffi-contract.md` prototype-safe contract).
- **Regression tests:**
  Updated `tests/codegen/codegen/multi-type-optimizations.mjs` (`div bottom (-1)` / `mod bottom (-1)`) and `tests/codegen/ffi/pure-ffi-and-json-contracts.mjs` (added `--dev` parity assertions for `Foreign.Object.lookup`/`member` on `"__proto__"`, `"toString"`, and `"constructor"`).

---

## 5. `[Perf]` Direct `Data.Array.ST.Partial` Indexing and Expression-Position `Ord` Deforestation

- **Commits:** `cbda781`, `0b2e51c`
- **Files:** `src/Purjs/Foreign/Contracts.purs`, `src/Purjs/CodeGen/ArrayST.purs`, `src/Purjs/CodeGen/Convert.purs`, `src/Purjs/JsPass/OrdDeforest.purs`, `src/Purjs/JsPass/OrdDeforest/Iife.purs`, `tools/check/conventions-baseline.json`, `tests/codegen/jspass/adt-iife-ord-optimizations.mjs`
- **Bottlenecks addressed:** `purs-deflate` Bottleneck 1 (`Data.Array.ST.Partial.peek`/`poke`) and Bottleneck 6 (`Data.Ord.min`/`max` on `Int`, generalized across all 5 primitive `Ord` types).
- **Design and generality:**
  - **Contract-verified `Data.Array.ST.Partial` (`ArrayST.purs`):** Registered official Registry SHA-256 digest `bde7b65aadefe4738a9bdeecf9dfc64599844560c6e84e645f541730bd68b816` in `Purjs.Foreign.Contracts`. Inlined `peekImpl` -> `arr[ix]` and `pokeImpl` -> `arr[ix] = val` (statement/continue position) or `(arr[ix] = val, undefined)` (value/return position, preserving exact `Unit` return) uniformly for all element types (`Int`, `Number`, `String`, `Boolean`, `Record`, ADT, `newtype`). Falls back automatically when `Data.Array.ST.Partial/foreign.js` is patched. Extracted ST array helpers out of `Convert.purs` into `ArrayST.purs`, reducing `Convert.purs` from 2181 to 2047 lines and ratcheting `tools/check/conventions-baseline.json`.
  - **IEEE-754-exact `OrdDeforest` (`OrdDeforest.purs`, `OrdDeforest/Iife.purs`):**
    `Data.Ord/foreign.js` defines `compare x y = x < y ? LT : x === y ? EQ : GT` (returning `GT` whenever either operand is `NaN`). Collapsing identical adjacent arms:
    - `LT == EQ` (`min x y`) -> `x <= y ? x : y`
    - `EQ == GT` (`max x y`) -> `x < y ? y : x` (never `>=`, which would mishandle `max 1.0 NaN`)
    is bit-for-bit identical to `Data.Ord` across `Int`, `Number` (including `NaN`, `-0.0`, `+0.0`, `-Infinity`, `+Infinity`), `String`, `Char`, `Boolean`, and `newtype`.
    Extended `OrdDeforest` with expression-position IIFE deforestation (`tryDeforestIifeAt` + `OrdDeforest/Iife.purs`), covering `JsConst`, `JsLet`, `JsExprStmt`, `JsReturn`, `JsIf` conditions, and `JsFor` loop-entry `initExpr`/`endIdent` headers (while never hoisting out of loop bodies/conditions/steps and snapshotting any non-atomic, shadowed, or mutated operand at the original comparison point).
- **Generated code inspection (`purs-deflate` `Codec.Deflate.*`):**
  - `Data.Array.ST.Partial` calls remaining across all 9 `Codec.Deflate.*` modules: **0** (all hot loops emit direct `combined[i] = litLens[i]`, `const f = clFreqs[s]`, `const tok = tokens[i]`).
  - `ordInt` calls remaining across all 9 `Codec.Deflate.*` modules: **0** (including all 6 `for` upper-bound `min` loops, now emitted as `for (let p = pos + 1 | 0, $end = $0 <= $1 ? $0 : $1; p < $end; p = p + 1 | 0)`).
  - Full `purs-deflate` test suite: `PASS=215 FAIL=0 DIGEST=5a02fc5c`.
- **Regression test:**
  `tests/codegen/jspass/adt-iife-ord-optimizations.mjs`: verifies `ST.Partial` peek/poke (including return-position `poke` and custom `--ffi` fallback) and `OrdDeforest` `min`/`max`/`clamp`/`ST.for` bound across `Int`, `Number` (`NaN`, `-0.0`, `+0.0`, `+/-Inf`), `String`, `Char`, `Boolean`, `Record`, ADT, `newtype`, and mutated `STRef`s.

---

## 6. `[Perf]` `charAt + toCharCode` Fusion, `Maybe` `if/else` Deforestation, and Single-Use Local Loop Inlining

- **Commits:** `8c50fd4`, `0b2e51c`
- **Files:** `src/Purjs/JsPass/IifeSimplify.purs`, `src/Purjs/JsPass/IifeSimplify/InlineLocal.purs`, `src/Purjs/JsPass/MaybeDeforest.purs`, `src/Purjs/JsPass/Pipeline.purs`, `tests/codegen/jspass/adt-iife-ord-optimizations.mjs`
- **Bottlenecks addressed:** `purs-symfony-routing` §5a (`charAt` + `toCharCode` 1-char substring allocation) and `purs-csv` §6 (inner arrow closure allocation inside `ST.while`).
- **Design and generality:**
  - **ECMA-262-exact `charAt` + `charCodeAt` fusion (`IifeSimplify.purs`):**
    Rewrites both direct `s.charAt(i).charCodeAt(0)` and adjacent dead-temp `const t = s.charAt(i); const c = t.charCodeAt(0);` (or `return t.charCodeAt(0);`, checking TDZ/shadowing safety) into `s.charCodeAt(i)`. Exact for all strings and indices including out-of-bounds (`"".charCodeAt(0)` === `s.charCodeAt(i)` === `NaN`) and UTF-16 surrogate pairs.
  - **`MaybeDeforest.tryRewriteIfElse` (`MaybeDeforest.purs`):**
    Deforests `const $0 = cond ? ctorT : ctorF; if ($0 !== Nothing) { ... } else { ... }` (the standard shape of `fromMaybe d (toCharCode <$> SCU.charAt i s)`), eliminating both the `{ _1: ... }` box and the intermediate `charAt` string.
  - **`InlineLocal.inlineConstLocalCalls` (`IifeSimplify/InlineLocal.purs`, `Pipeline.purs`):**
    Extracted tail-call inlining into `InlineLocal.purs` and added `inlineConstLocalCalls` (scheduled after `TcoRecordOpt` and `ScalarInduction` so record/induction loop optimizations still run first). Inlines single-use non-recursive local functions `const fn = (params) => { body }; const res = fn(args);` when `fn` does not escape, with:
    - copy-init cleanup (`const p$copy = e; let p = p$copy;` -> `let p = e;`),
    - fresh `outId` whenever `res` is shadowed anywhere inside `body` (`allBoundInStmts`),
    - label-free `break` for single `while (true)` TCO loops (and labeled `break` for multi-statement bodies).
- **Generated code inspection:**
  - `purs-symfony-routing` `Symfony.Routing.RadixTree/index.js`: `codePointAt$u` emits direct `const u0 = s.charCodeAt(idx);` and `const u1 = $cs.charCodeAt($ci);` with zero `Just` allocation and zero `.charAt(`.
  - `purs-csv` `Csv.Core/index.js`: the `if (act === 8)` inner scanner inside `ST.while` is completely inlined as `let runEnd; let go$a0 = p + 1 | 0; while (true) { ... runEnd = i; break; }` with zero per-field closure allocation. Full suite passes `TEST SUITE PASSED: 477/477 cases (digest=38e38c75)`.
- **Regression test:**
  `tests/codegen/jspass/adt-iife-ord-optimizations.mjs`: covers `hashCase`, `hashFromMaybe`, `codePointEarly` (including astral UTF-16 surrogates `"\x01F600"` and out-of-bounds indices), `whileWithScanner`, and `whileWithEscapingClosures` (verifying escaping closures inside `ST.while` are preserved intact).

---

## Verification Summary

### Compiler Test Suites (all run with `CARGO_BUILD_JOBS=2 GOMAXPROCS=2 RAYON_NUM_THREADS=2`)

| Suite | Result |
|---|---|
| `npm run format:check` | PASS (all `.purs`, `.js`, `.mjs`, `.json`, `.yaml` formatted) |
| `npm run check:conventions` | PASS (125 modules checked: 0 errors, 0 warnings; debt reduced) |
| `npm run check:charts` | PASS (7 SVGs and README refs up to date) |
| `npm run check:docs` | PASS (29 docs checked: 0 errors, 0 warnings) |
| `npm run check:version-sync` | PASS (6 files synchronized) |
| `npm run check:shell` | PASS (4 shell scripts checked) |
| `tools/check/check-commit-msg.mjs` | PASS (all 7 commits valid, zero em-dashes) |
| `npm run test:golden` | PASS (7 files across 4 cases match) |
| `npm run test:codegen` | PASS (35/35 tests passing, 0 failed) |
| `test:passing` (`--release`, `--mode both --runtime both --jobs 2`) | PASS (307 passed, 0 failed, 61 skipped; Node V8 + Bun JSC, modular + bundle, 61.8s) |
| `test:passing` (`--dev`, `--mode both --runtime both --jobs 2`) | PASS (307 passed, 0 failed, 61 skipped; Node V8 + Bun JSC, modular + bundle, 68.5s) |

Note on `npm run check:toolchain`: in this sandbox, the read-only symlinks `../purescript-backend-optimizer-purjs` (`68e4a02f7e69`) and `../mu-purjs` (`2f5d4311bcc8`) sit on newer blitz-24h revisions than pinned in `tools/check/toolchain.json`; `toolchain.json` was intentionally left untouched so merge compatibility with upstream main is preserved.

### `purs-diff-fuzz/findings/purjs/*` Matrix

| Fixture | Root Cause | `--dev` | `--release` | Status |
|---|---|---|---|---|
| `runtime-crash-5fb601f7` | `RC-S1` (`floatCommonBranchAbs` single-module) | `[32]` | `[32]` | **FIXED** (matches official `purs` JS) |
| `runtime-crash-b1542645` | `RC-S1` (`floatCommonBranchAbs` 3-module MTL) | `R:[13]:13` | `R:[13]:13` | **FIXED** (matches official `purs` JS) |
| `output-mismatch-8a7cfd5f` | `RC-J1` (`div (-2147483648) (-1)`) | `2147483648|0` | `2147483648|0` | **FIXED** (matches official `purs` JS) |
| `output-mismatch-55456569` | `RC-J2` (`Foreign.Object.lookup "__proto__"`) | `Nothing` | `Nothing` | **ALIGNED** (`Object.hasOwn` contract in both modes) |
| `output-mismatch-cd62c5c7` | `RC-S2` (`0.0 - 0.0 -> -0.0`) | `+0.0` | `-0.0` | Out-of-scope (shared PBO constant folder, `fix-pbo`) |
| `compile-error-444ab399` | `RC-S3` (`Record.merge` `Prim.Row.Nub`) | compile error | compile error | Out-of-scope (shared `mu` typechecker, `fix-mu`) |
| `output-mismatch-5b9d2cb3` | `RC-B2` (`zshr (-2) 0` signed/unsigned) | `-2` | `-2` | Out-of-scope (P3 spec boundary in `purescript-integers`) |

### Rewrite Repositories Verified End-to-End in `/tmp`

- **`purs-symfony-routing`** (`--release`, manual `pure unit` workarounds stripped from `src/Symfony/Routing/Encoding.purs`): `TEST_SUITE passed=363/363 failed=0 digest=433398141`; `RadixTree.codePointAt` emits direct `s.charCodeAt(idx)` with zero `.charAt(`.
- **`purs-toml`** (`--spago --main Test.Main` failed as expected, followed by `--spago --spago-test --main Test.Main` on the same output directory without `--force`): `purs-toml unit suite: 94 / 94 passed`.
- **`purs-deflate`** (`--release`): `PASS=215 FAIL=0 DIGEST=5a02fc5c`; 0 `Data.Array.ST.Partial` calls and 0 `ordInt` calls across all 9 `Codec.Deflate.*` modules.
- **`purs-csv`** (`--release`): `TEST SUITE PASSED: 477/477 cases (digest=38e38c75)`; `Csv.Core` `act === 8` inner scanner inlined directly into `ST.while` with zero closure allocation.

---

## Merge Notes

1. Merge `blitz-fix/purjs` cleanly into `purjs` `main` (all commits are incremental, formatted with `purs-tidy` + `prettier`, pass `check:conventions`, `check:docs`, `check-commit-msg`, `test:golden`, `test:codegen`, and `test:passing` in both `--release` and `--dev`).
2. Because `bin/purjs.js` and `bin/purjs-native` are gitignored build artifacts, rebuild both after merging:
   - `npm run build` (regenerates `bin/purjs.js`)
   - `npm run build:native` (regenerates `bin/purjs-native` if shipping native binary)
3. Once `fix-pbo` (`RC-S2`) and `fix-mu` (`RC-S3`) are merged into their respective repos, bump `tools/check/toolchain.json` to the reviewed commit SHAs and re-run `npm run check`.
