# Contributing to `purjs`

Welcome! Contributions (including AI-assisted contributions) are very welcome.

`purjs` compiles PureScript to ES2022+ JavaScript using embedded [mu](https://github.com/0x000000000000000000001/mu) and our TAST fork of `purescript-backend-optimizer` (PBO), distributed as both an autonomous native binary (`bin/purjs-native`, compiled to Rust via `purust`) and a byte-identical Node.js host (`bin/purjs.js`).

## Local setup

```bash
npm ci                       # Install dev dependencies and build bin/purjs.js
npm run check:toolchain      # Verify local PBO and mu checkouts and pinned revisions
npm run check                # Format, conventions, docs, version-sync, shell, build, golden, codegen
```

To build the autonomous native binary via `purust`:

```bash
npm run build:native
```

See [Development guide](docs/development.md) and [Testing guide](docs/testing.md) for full details.

## Guidelines

- Keep all optimization passes general, semantics-preserving, and pure (no benchmark-specific pattern matches).
- Test optimizations across multiple types (`Int`, `Number`, `String`, `Boolean`, `Record`, ADT, `newtype`) and IEEE-754 edge cases (`NaN`, `-0.0`, `±Inf`).
- Keep `bin/purjs.js` and `bin/purjs-native` byte-for-byte identical (`tools/check/check-output-identity.mjs hosts`).
- Every module under `src/` with `foreign import` must provide matching `.js` and `.rs` host FFI companions.
- Use Conventional Commits for PR titles and commits (`feat(codegen): ...`), checked by `npm run check:commit`.
- Ensure `npm run check` passes cleanly (`0` convention violations, `0` doc errors/warnings, green goldens and codegen tests).
