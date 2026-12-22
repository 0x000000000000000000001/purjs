# Architecture

`purjs` compiles PureScript source code to ES2022+ JavaScript in a single autonomous pipeline, written in PureScript and compiled natively via `purust` (with a byte-identical Node.js host fallback `bin/purjs.js`).

## End-to-end pipeline

1. **Frontend (`Purjs.Frontend.*`, embedded `mu`):**
   - Discovers workspace modules from `spago.yaml` / `spago.lock` (or `--sources` / `--from-corefn`).
   - Parses, typechecks, and lowers PureScript to an in-memory Typed CoreFn (TAST) representation with source spans preserved.
   - Prunes unreachable modules from `--main <Module>` and reuses a lazy stub sidecar (`output/.mu-cache/purjs-stubs-v1.bin`) so unchanged modules skip full deserialization on incremental builds.
2. **Contractual FFI verification (`Purjs.Foreign.JsFiles`):**
   - Reads sibling `.js` FFI files in parallel (`HostFs.statFilesPar` + `HostFs.readTextFilesPar`).
   - Computes SHA-256 digests against known official Registry contracts (`Purjs.Foreign.Contracts`) so specialized inline intrinsics activate only when the `.js` file matches byte-for-byte.
3. **Optimization & cross-module analysis (`purescript-backend-optimizer` + `Purjs.TastPass.*`):**
   - Runs PBO's parallel module optimizer (`buildModulesParallelWithBindingLookupAndProfile`) with `Purjs.CodeGen.Directives` and early-cutoff dependency observation.
   - Applies typed AST passes (thunk fusion, counted endomorphism fusion, cross-module static specialization, simplification) in Release mode (bypassed in `--dev`). See [ADR-0002](decisions/ADR-0002-tast-passes-and-pbo-upstreaming.md) for the upstreaming plan into PBO.
4. **JavaScript code generation (`Purjs.CodeGen.*` -> `Purjs.JsAst`):**
   - Lowers optimized TAST expressions, data constructors, records, uncurried/curried calls, and contractual array/string/ST/Ref/Object operations into a typed `JsAst`.
   - Uses monomorphic `{ tag, _1, ... }` objects for data ADTs and raw integers for nullary enum ADTs (see [ADR-0001](decisions/ADR-0001-typed-es2022-abi.md)).
5. **JavaScript AST passes (`Purjs.JsPass.*`):**
   - Runs target-specific JS passes in Release mode: self and mutual tail-call loop lowering, record/tuple TCO scalarization (with aliasing guards), dead binding elimination, and `Effect`/`ST` thunk cleanup.
6. **Printing, Source Maps v3 & bundling (`Purjs.Printer`, `Purjs.SourceMap`):**
   - Formats deterministic ES2022+ modular ESM (`output/<Module>/index.js`) and optional ECMA-426 Base64-VLQ Source Maps v3 (`index.js.map`, pure PureScript with zero FFI so JS == Native output is byte-identical).
   - For `--bundle` / `--bundle-only`, stitches pre-rendered per-module `BundleBlock` units in topological order with module-scoped external `import` hoisting.
7. **Parallel workers & incremental cache v2 (`Purjs.Build.*`):**
   - Overlaps PBO optimization with a FIFO DAG-aware codegen/print/emit worker pool (`Purjs.Build.Parallel`).
   - Stores sectioned binary cache artifacts (`PURJS-CACHE-V1` + `meta-index-v1.bin` + `disk-stat-v1.bin`) with early-cutoff validation (`Purjs.Build.ModuleCache`), avoiding downstream recompilation when edits preserve exported types, arities, constructors, dictionaries, and inlined implementations.

## Layer boundaries

Enforced automatically by `npm run check:conventions`:

- `Purjs.Budget`, `Purjs.RuntimeNames`: dependency-free leaf modules.
- `Purjs.JsAst.*`: base AST layer.
- `Purjs.Frontend.*`: `mu` bridge and workspace loading.
- `Purjs.TastPass.*`: pure TAST-to-TAST passes (cannot import CodeGen, JsPass, Printer, Frontend, or Build).
- `Purjs.CodeGen.*`: TAST-to-JsAst lowering (cannot import Printer, Frontend, or Build).
- `Purjs.JsPass.*`: JsAst-to-JsAst passes.
- `Purjs.Printer`, `Purjs.SourceMap`: deterministic formatting and VLQ encoding.
- `Purjs.Build.*` and `Main.*`: caching, parallelism, watch mode, CLI orchestration.

