# `purjs` documentation

`purjs` is an autonomous PureScript-to-ES2022+ JavaScript compiler binary (embedding `mu`, our TAST fork of `purescript-backend-optimizer`, and JIT-oriented ES2022+ codegen). It is a drop-in replacement for `purs` (+ `purs-backend-es`) with zero library ports and 100% compatibility with the official PureScript Registry and npm.

## User guides

- [Quickstart](quickstart.md): install `purjs`, scaffold a project with `purjs init`, or build an existing Spago project.
- [Migration guide](migration.md): switch an existing `purs` or `purs-backend-es` project to `purjs`.
- [FFI & Runtime ABI](ffi-contract.md): standard ES module `.js` FFI, contractual SHA-256 intrinsics, and monomorphic ADT representation.
- [Deployment (Node, Bun, Deno, browsers)](deployment.md): modular ESM with Vite/esbuild/Rollup, single-file `--bundle-only`, and Source Maps v3.
- [CLI reference](cli.md): every flag, output layout, cache control, `--watch`, `--source-maps`, and `--profile-build`.
- [Nix guide](nix.md): reproducible builds and development shells with `flake.nix` and `shell.nix`.
- [Limitations](limitations.md): honest boundaries on legacy `.value0`/`instanceof` FFI, `--bundle-only` dynamic imports, and toolchain scope.
- [Troubleshooting & FAQ](troubleshooting.md): diagnosing common Spago, FFI, stack size, and cache issues.

## Quality & governance

- [Quality record](quality.md): verified test suites, 307/307 upstream passing fixtures, 36 Registry packages, JS == Native identity, and benchmark guardrails.
- [Publication scope](publication-scope.md): SemVer 2.0.0 policy, supported targets, provenance attestations, and release channels.

## Compiler internals & contributing

- [Architecture](architecture.md): end-to-end pipeline (`mu` -> PBO -> TAST passes -> CodeGen -> JsPass -> Printer/SourceMap -> incremental cache v2).
- [Development guide](development.md): building both the JS host and Rust native binary, running checks, and updating golden snapshots.
- [Testing guide](testing.md): codegen, golden, passing fixtures, Registry libraries, examples, and CI benchmark guardrails.
- [Architecture Decision Records (ADRs)](decisions/README.md): rationale for key design choices.

