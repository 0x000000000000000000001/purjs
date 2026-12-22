# Migration guide (`purs` and `purs-backend-es`)

`purjs` is designed as a drop-in replacement for `purs` (+ `purs-backend-es`) in existing Spago workspaces.

## Migrating from `purs` (official JS backend)

1. **Keep your `spago.yaml` unchanged.** Official Registry packages (`prelude`, `effect`, `aff`, `argonaut`, `halogen`, `node-*`, `web-*`, etc.) work directly with zero library ports.
2. **Fetch packages once with Spago:**
   ```bash
   spago fetch
   ```
3. **Replace `spago build` / `purs compile` with `purjs`:**
   ```bash
   purjs --main Main               # Release modular ESM (output/Main/main.mjs)
   purjs --dev --watch --main Main # Fast incremental development loop
   ```
4. **Check legacy `.js` FFI for internal ADT inspection:**
   Like `purs-backend-es` (Arista), `purjs` represents ADTs as compact monomorphic objects (`{ tag, _1, ... }`) and raw integer enum tags rather than legacy `purs` class constructors (`new Just(x)` / `x instanceof Just` / `x.value0`). If any custom `.js` FFI file inspects `.value0` or uses `instanceof` on a PureScript ADT, pass constructor or pattern-matching callbacks from PureScript instead (see [FFI & Runtime ABI](ffi-contract.md)). All standard PureScript Registry packages already follow this convention.

## Migrating from `purs-backend-es` (Arista)

If your codebase already builds with `purs-backend-es`, migration is almost always a single command swap:

- `purjs` adopts the same `{ tag, _1, ... }` ADT convention as `purs-backend-es`.
- `purjs` replaces BOTH `purs compile --codegen corefn` and `purs-backend-es build` in one native binary (embedding `mu`, our TAST fork of PBO, and ES2022+ codegen).
- Pass `--source-maps` to emit ECMA-426 Source Maps v3 (`index.js.map`) alongside every modular ES module.
- Pass `--bundle-only` to emit a single self-contained `output/<Main>/main.bundle.mjs`, or keep default modular ESM (`output/<Module>/index.js`) to feed into `esbuild`, Vite, or Rollup.

## Coexisting with `purs ide` or `iris` in your editor

`purjs` does not replace your editor's LSP. Keep using `purescript-language-server` (`purs ide`) or `purescript-analyzer` (`iris`):

- `purjs` ignores upstream non-TAST `corefn.json` files written by `purs ide` inside `output/`.
- If you prefer strict separation, pass `--output build` to isolate `purjs` outputs and caches from `output/`.
- To wire `purjs` as your editor's build command, `purjs` supports `purs`-compatible `--json-errors` diagnostics:
  ```json
  {
    "purescript.buildCommand": "purjs --dev --json-errors --main Main"
  }
  ```

