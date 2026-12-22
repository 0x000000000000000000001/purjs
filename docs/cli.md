# CLI reference

Run `purjs --help` for the built-in summary.

## Commands

| Command | Description |
| --- | --- |
| `purjs [options]` | Compile PureScript sources to ES2022+ JavaScript |
| `purjs init <dir>` | Scaffold a minimal runnable PureScript + JS FFI project in `<dir>` |
| `purjs --version` | Print `purjs <version>` and exit |
| `purjs --help` | Print CLI usage and exit |

## Input & workspace selection

| Flag | Description |
| --- | --- |
| `--spago` | Discover sources via `spago.yaml` / `spago.lock` (default when `spago.yaml` is present) |
| `--spago-test` | Include `test/` sources declared in `spago.yaml` |
| `--spago-package <name>` | Select a specific package in a multi-package Spago workspace |
| `--sources <glob>` | Explicit source glob(s) (repeatable), bypassing Spago discovery |
| `--from-corefn` | Compile from pre-generated TAST `output/*/corefn.json` instead of embedded `mu` |
| `--main <Module>` | Root entry module (prunes unreachable modules and generates `main.mjs` / `main.bundle.mjs`) |
| `--output <dir>` | Output and cache directory (default: `output`) |

## Emission & optimization modes

| Flag | Description |
| --- | --- |
| *(default)* | Release optimizations, modular ESM (`output/<Module>/index.js` + `output/<Main>/main.mjs`) |
| `--dev` | Fast development profile (skips heavy TAST/JsPass optimization passes for minimal edit-compile latency) |
| `--bundle` | Emit both modular ESM and a single-file bundle (`output/<Main>/main.bundle.mjs`) |
| `--bundle-only` | Emit only the single-file bundle (`output/<Main>/main.bundle.mjs`) |
| `--source-maps` | Emit ECMA-426 Source Maps v3 (`index.js.map` + `//# sourceMappingURL=index.js.map`) for modular ESM |
| `--emit-tcorefn` | Also write typed CoreFn (`corefn.json`) files |
| `--rewrite-limit <n>` | Override PBO per-module rewrite step limit |

## Caching, parallelism & developer workflow

| Flag | Description |
| --- | --- |
| `--watch` | Watch `.purs`, `.js`, `spago.yaml`, `spago.lock`, and `package.json` for changes and rebuild incrementally |
| `--jobs <n>` | Set worker concurrency (defaults to `PURJS_JOBS` env var or detected performance cores) |
| `--no-cache` | Disable persistent incremental module cache v2 and stub cache |
| `--force-build` | Force `mu` frontend recompilation of all modules |
| `--profile-build` | Emit structured JSON phase timings (`[purjs-profile] { ... }`) on stderr |
| `--verbose` | Print detailed phase timings and cache hit/miss statistics |
| `--quiet`, `-q` | Suppress non-error progress output (mutually exclusive with `--verbose`) |
| `--json-errors` | Emit `purs`-compatible JSON diagnostics for editor / LSP integration |
| `--censor-codes <codes>` | Comma-separated warning codes to silence |
| `--strict-warnings` | Treat compiler warnings as errors |

