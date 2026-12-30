# CLI reference

Run `purjs --help` for the built-in summary.

## Commands

| Command | Description |
| --- | --- |
| `purjs [options]` | Compile PureScript sources to ES2022+ JavaScript |
| `purjs init <dir>` | Scaffold a minimal runnable PureScript + JS FFI project in `<dir>` |
| `purjs daemon start\|stop\|status` | Start, stop, or inspect the resident Unix socket build daemon |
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
| `--roots <csv>` | Comma-separated root modules (repeatable) enabling multi-entry reachability and Release `Purlog.Demand` pruning across all listed roots |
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
| `--daemon` | Route the build through the resident Unix socket daemon (auto-starts if not running; also enabled by `PURJS_DAEMON=1` outside CI). Mutually exclusive with `--no-daemon` and `--watch`. |
| `--no-daemon` | Force a one-shot CLI build even when `PURJS_DAEMON=1` is set |
| `--socket <path>` | Override the Unix socket path used by `--daemon` and `purjs daemon` |
| `--jobs <n>` | Set worker concurrency (defaults to `PURJS_JOBS` env var or detected performance cores) |
| `--no-cache` | Disable persistent incremental module cache v2 and stub cache |
| `--force-build` | Force `mu` frontend recompilation of all modules |
| `--profile-build` | Emit structured JSON phase timings (`[purjs-profile] { ... }`) on stderr |
| `--verbose` | Print detailed phase timings and cache hit/miss statistics |
| `--quiet`, `-q` | Suppress non-error progress output (mutually exclusive with `--verbose`) |
| `--json-errors` | Emit `purs`-compatible JSON diagnostics for editor / LSP integration |
| `--censor-codes <codes>` | Comma-separated warning codes to silence |
| `--strict-warnings` | Treat compiler warnings as errors |

## Build daemon (`purjs daemon`)

```bash
purjs daemon start [--socket <path>]   # Start the persistent build daemon in the background
purjs daemon status [--socket <path>]  # Print PID, uptime, request count, cached workspaces (exits 1 if stopped)
purjs daemon stop [--socket <path>]    # Stop the daemon and unlink its Unix socket
```

The build daemon is **strictly opt-in** (zero background processes are started unless `--daemon`, `PURJS_DAEMON=1`, or `purjs daemon start` is used). It keeps resolved Spago discovery, `mu` interfaces, and pack caches warm in RAM while emitting outputs identical to a one-shot CLI build.

- Auto-starts detached on the first `purjs --daemon ...` (or `PURJS_DAEMON=1` outside CI) invocation.
- Uses a private (`0600`) Unix socket keyed on `(executable, size, mtime)` under `/tmp` (override with `--socket` or `PURJS_DAEMON_SOCKET`).
- Caps cached workspaces at 4 (LRU), exits automatically and removes its socket after 30 minutes of inactivity (`PURJS_DAEMON_IDLE_SECS`, `0` to disable) or on `SIGINT`/`SIGTERM`, and falls back transparently to a one-shot build when Unix sockets are unavailable (Windows or the Node.js host).

## Environment variables

| Variable | Effect |
| --- | --- |
| `PURJS_DAEMON=1` | Opt into the persistent build daemon by default (ignored when `CI=true`, `--no-daemon`, or `--watch` is passed). |
| `PURJS_DAEMON_SOCKET` | Override the default per-binary Unix socket path used by `--daemon` and `purjs daemon`. |
| `PURJS_DAEMON_IDLE_SECS` | Idle auto-shutdown timeout in seconds for the build daemon (default `1800` = 30 minutes; `0` disables). |
| `PURJS_JOBS` | Default worker concurrency when `--jobs` is not passed. |

