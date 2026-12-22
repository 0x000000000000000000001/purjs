# Changelog

All notable changes to `purjs` are documented in this file.

## Unreleased (`0.1.0`, preparing `1.0.0`)

- Autonomous PureScript-to-ES2022+ JavaScript compiler embedding `mu`, our TAST fork of `purescript-backend-optimizer`, and JIT-oriented ES2022+ codegen, shipping both a standalone native binary (`purjs-native`, compiled to Rust via `purust`) and a byte-identical Node.js host (`bin/purjs.js`).
- Zero `purjs-*` library forks: 100% drop-in compatibility with official PureScript Registry packages, existing `.js` FFI modules, and npm packages across Node.js 20+, Bun, Deno, and browsers.
- Typed ES2022+ runtime ABI: unboxed integer nullary enums, monomorphic `{ tag, _1, ... }` ADTs, erased `newtype`s, exact wrapping 32-bit `Int`, IEEE-754 `Number`, UTF-16 `String`/`Char`, and replayable `Effect`/`ST` semantics.
- General optimization pipeline: TAST passes (thunk fusion, counted endomorphism fusion, cross-module static specialization, simplification), contractual SHA-256-verified FFI loop intrinsics with transparent fallback, and JsPass self/mutual TCO and record/tuple scalarization.
- Full developer workflow: modular ESM (default), `--bundle` / `--bundle-only` with module-scoped external import hoisting, pure PureScript Source Maps v3 (`--source-maps`), `--dev` fast path, `--watch`, `--jobs <n>` parallel workers, sectioned binary incremental cache v2 with early cutoff, `--from-corefn`, `--profile-build`, `--json-errors`, and `purjs init`.
- Verified by `307/307` upstream PureScript passing fixtures (Node + Bun, modular + bundle, Release + `--dev`), `36` official Registry library suites, `b8x` (2,711 modules), golden/unit/multi-type/FFI-fallback suites, JS == Native output identity checks, runnable examples (including `task-list-api` and `browser-demo`), Nix flake, and CI/CD workflows with build provenance and OIDC Trusted Publishing.
