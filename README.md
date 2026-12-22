<p align="center">
  <img src="assets/purjs-logo-badge.png" alt="purjs logo" height="80" />
</p>

<h1 align="center">🟨<br>purjs</h1>

<p align="center">
  Compile PureScript to <strong>super-optimized ES2022+ JavaScript</strong> for <strong>Node.js, Bun, Deno, and browsers</strong>.
</p>

<p align="center">
  <strong>Faster than <code>purs</code> JS</strong> and <strong>hand-written JS</strong>, with <strong>blazing-fast builds</strong>, from a <strong>single binary</strong>.
</p>

<p align="center">
  Written in PureScript · Compiled to a native binary by <a href="https://github.com/0x000000000000000000001/purust"><code>purust</code></a>
</p>

<p align="center">
  <strong><a href="https://github.com/purescript/purescript"><code>purs</code></a> drop-in replacement · Zero GHC · Just JS</strong>
</p>

---

`purjs` is an **autonomous native binary** (written in PureScript and compiled to Rust by [purust](https://github.com/0x000000000000000000001/purust)) embedding the [mu](https://github.com/0x000000000000000000001/mu) micro-compiler,
[`purescript-backend-optimizer`](https://github.com/aristanetworks/purescript-backend-optimizer) (TAST fork), and JIT-oriented ES2022+ JavaScript codegen.
It is a **drop-in replacement for `purs` (+ `purs-backend-es`)**: it emits clean modular ESM (with optional Source Map v3) or a single self-contained bundle, works out of the box with 100% of the official PureScript Registry, existing `.js` FFI files, and npm packages, and runs on **Node.js 20+**, **Bun**, **Deno**, and modern browsers.
Targets **Linux amd64**, **Linux arm64**, and **macOS arm64**.

> Runtime and compile-time performance are under continuous improvement. If your codebase hits a corner case or an unexpected slowdown, please [open an issue](https://github.com/0x000000000000000000001/purjs/issues) with a minimal repro. Quick-and-dirty issues or repros written by AI are welcome: what matters most is getting feedback to keep improving the compiler.

![purjs single-binary pipeline: PureScript source through purjs into super-optimized ES2022+ modular ESM or single-file bundle, drop-in replacement for purs with zero GHC](docs/assets/purjs-funnel.png)

## Try it and delete it (no global install)

Install in a temporary folder without touching `~/.local/bin` or your `PATH`:

```bash
mkdir -p /tmp/purjs-try && cd /tmp/purjs-try
curl -fsSL https://raw.githubusercontent.com/0x000000000000000000001/purjs/main/install.sh | PURJS_INSTALL_DIR="$PWD" sh
./purjs init hello && cd hello
```

Compile:

```bash
../purjs --main Main
```

Run:

```bash
node output/Main/main.mjs
```

Clean up everything afterwards:

```bash
cd ~ && rm -rf /tmp/purjs-try
```

## Quick start

Install `purjs` globally:

```bash
curl -fsSL https://raw.githubusercontent.com/0x000000000000000000001/purjs/main/install.sh | sh
```

Start a new project:

```bash
purjs init hello && cd hello
purjs --main Main && node output/Main/main.mjs
```

Or in an existing [Spago](https://github.com/purescript/spago) project (zero changes to `spago.yaml` or `.js` FFI):

```bash
spago fetch                                                          # Once, to populate .spago/ and spago.lock
purjs --main Main && node output/Main/main.mjs                       # Release build (default, modular ESM)
purjs --dev --watch --source-maps --main Main                        # Fast incremental dev loop with Source Maps v3
purjs --main Main --bundle-only && node output/Main/main.bundle.mjs  # Single-file self-contained bundle
```

Keep your existing PureScript IDE/LSP setup (see [Editor and LSP](#editor-and-lsp)).

<details>
<summary>Pin a version, download manually, or use Nix / npm</summary>

<!-- purjs:install:start -->
Pin a specific version (`0.1.0`; `install.sh` verifies SHA-256 automatically):

```bash
# Installer script
curl -fsSL https://raw.githubusercontent.com/0x000000000000000000001/purjs/main/install.sh | PURJS_VERSION=0.1.0 sh

# Optional npm package (JS host on Node.js 20+, for Spago/npm workspaces)
npm install --save-dev --save-exact --ignore-scripts purjs@0.1.0

# Nix flake (see docs/nix.md)
nix run github:0x000000000000000000001/purjs/v0.1.0 -- --version

# Source checkout
git clone https://github.com/0x000000000000000000001/purjs.git && cd purjs && git checkout v0.1.0
```

- **Manual binary:** download `purjs-0.1.0-<target>` and its `-SHA256SUMS` from [release `v0.1.0`](https://github.com/0x000000000000000000001/purjs/releases/tag/v0.1.0) (or [all releases](https://github.com/0x000000000000000000001/purjs/releases)), verify, `chmod +x`, and place on `PATH` as `purjs`.
<!-- purjs:install:end -->

```bash
# Isolate caches and emitted ES modules in a custom directory
purjs --output build --main Main

# Emit both modular ESM and a single-file bundle, with Source Maps v3
purjs --main Main --bundle --source-maps

# Compile from pre-generated TAST CoreFn instead of embedded mu
purjs --from-corefn --output output --main Main
```

- **All CLI flags:** run `purjs --help` or read the [CLI reference](docs/cli.md).
- **Nix guide:** see [docs/nix.md](docs/nix.md) for reproducible development shells and `nix build`.

<!-- purjs:source-version:start -->
For installation, start with the [latest published release](https://github.com/0x000000000000000000001/purjs/releases/latest)
and the guides at its tag. This guide targets the version in this checkout:
`purjs@0.1.0`.
<!-- purjs:source-version:end -->

</details>

## Performance

Lower is better. Measured on Apple M4 Pro (macOS arm64, Node 24 / V8, Bun). Full results in [polypurs](https://github.com/0x000000000000000000001/polypurs) · [Quality record](docs/quality.md).

### Runtime

**3.7× faster** than `purs` JS (`92.43 ms` vs `340.71 ms`, `0.27x`), **2.4× faster** than `purs-backend-es` (Arista, `226.37 ms`), **3.1× faster** than [Iris](https://github.com/purefunctor/purescript-iris) (`285.56 ms`), and **faster than hand-written functional JS** (`115.35 ms`) across all 151 benchmarks (and ahead of hand-written imperative JS across the 148-case pure computational suite: `38.08 ms` vs `38.19 ms`).

![Runtime comparison across 151 benchmarks: purjs vs JS FFI, Arista backend-es, iris, and purs JS (lower is better)](docs/assets/bench-runtime.svg?v=787d8cc9)

![Runtime comparison ratio vs C (-O3) across 151 benchmarks: purjs vs JS FFI, Arista backend-es, iris, and purs JS (lower is better)](docs/assets/bench-runtime-ratio-c.svg?v=c65f8f2c)

![Runtime comparison ratio vs purs JS across 151 benchmarks: purjs vs JS FFI, Arista backend-es, iris, and purs JS (lower is better)](docs/assets/bench-runtime-ratio-js.svg?v=197233e9)

<sub>Source table: [151 benchmarks](https://github.com/0x000000000000000000001/polypurs#javascript)<br>Related tables: [Full-suite comparison](https://github.com/0x000000000000000000001/polypurs#c-reference) · [Extended](https://github.com/0x000000000000000000001/polypurs#extended-results) · [Applications](https://github.com/0x000000000000000000001/polypurs#application-results)</sub>

### Compilation

**13× faster** than `purs → JS` in `--dev` (`3.72 s` vs `48.21 s`, **2.6× faster** than [Iris](https://github.com/purefunctor/purescript-iris) `9.79 s`) and **4.5× faster** in release (`10.79 s`) across [`b8x`](https://github.com/0x000000000000000000001/b8x.pub) (2,711 modules, cold + 3 incremental edits).

![End-to-end b8x compilation: PS to IR (mu) and JS (purjs --dev, iris, purjs, purs) (lower is better)](docs/assets/bench-b8x.svg?v=ca73d528)

![End-to-end b8x compilation ratio vs purs JS: PS to IR (mu) and JS (purjs --dev, iris, purjs, purs) (lower is better)](docs/assets/bench-b8x-ratio-js.svg?v=aca7df18)

**Incremental rebuilds (combined total of 3 single-file edit scenarios: entry literal, entry structural export, and shared utility):** **40× faster** than `purs → JS` in `--dev` (`0.55 s` vs `22.29 s`, `~0.18 s` per entry edit) and faster than [Iris](https://github.com/purefunctor/purescript-iris) (`7.07 s`) in both `--dev` (`0.55 s`) and release (`6.11 s`, `~0.25 s` per entry edit).

![Incremental b8x compilation (combined total of 3 single-file edits across 2,711 modules): PS to IR (mu) and JS (purjs --dev, purjs, iris, purs) (lower is better)](docs/assets/bench-b8x-inc.svg?v=e6e904b8)

![Incremental b8x compilation ratio vs purs JS (combined total of 3 single-file edits across 2,711 modules): PS to IR (mu) and JS (purjs --dev, purjs, iris, purs) (lower is better)](docs/assets/bench-b8x-inc-ratio-js.svg?v=81808202)

**Cold end-to-end compilation across 8 projects (`2,671` modules, `3,144` byte-identical emitted files between JS host and Rust native):** **7.5× faster** in release (`11.38 s` vs `85.28 s`) and **11.1× faster** in `--dev` (`7.65 s`).

![Cold end-to-end compilation across 8 projects: purjs Rust native (--dev and release) vs JS host (lower is better)](docs/assets/bench-compile.svg?v=4287824a)

![Cold end-to-end compilation ratio vs JS host across 8 projects: purjs Rust native (--dev and release) vs JS host (lower is better)](docs/assets/bench-compile-ratio-js.svg?v=8754b455)

<sub>Source table: [`b8x` JS vs Go vs PHP vs Rust](https://github.com/0x000000000000000000001/polypurs#focus-on-b8x-js-vs-go-vs-php-vs-rust-end-to-end-compilation-2711-modules-testmain)<br>Related table: [8 projects cold (vs JS host)](https://github.com/0x000000000000000000001/polypurs#-to-js)</sub>

## Zero library ports (Registry & npm compatible)

Unlike native-target backends (`gopurs`, `purust`, `phpurs`), `purjs` targets JavaScript directly and requires **zero `purjs-*` library forks**:

- **Official PureScript Registry out of the box**: `prelude`, `effect`, `console`, `arrays`, `strings`, `aff`, `argonaut`, `halogen`, `node-*`, `web-*`, and every other Registry package compile directly from your existing `spago.yaml` with no `extraPackages` overrides.
- **Standard `.js` FFI works as-is**: existing ES module `.js` files beside `.purs` modules are copied and linked untouched. For hot core Registry modules, `purjs` uses SHA-256-verified contractual intrinsics to inline fast unboxed JS loops automatically, and falls back transparently to the original `.js` file if modified.
- **Full npm & web ecosystem**: import Node.js built-ins (`node:*`), npm packages, and browser/Web APIs directly from `.js` FFI. Use modular ESM (`output/<Module>/index.js`) with Vite, esbuild, Rollup, browsers (`<script type="module">`), Node.js, Bun, or Deno, or pass `--bundle-only` for a standalone single-file script with zero external bundler.

## Why purjs?

PureScript offers a far stronger, explicit type system than TypeScript (higher-kinded types, type classes, row polymorphism, exhaustive ADTs, and tracked purity and effects), yet teams often stayed on TypeScript for its zero perf sacrifice and fast JS workflow. `purjs` removes that trade-off: the exact guarantees that make PureScript's type system expressive become optimization fuel for generating clean, JIT-friendly ES2022+ JavaScript.

- **PureScript's type system, without the runtime tax**: 3.7× faster than `purs` JS (`0.27x`), 2.4× faster than `purs-backend-es`, ahead of hand-written functional JS across all 151 benchmarks, and ahead of hand-written imperative JS across the 148-case pure suite on V8 (Node.js) and JavaScriptCore (Bun). TAST specialization, fusion, ADT/record/`Ord` deforestation, and monomorphic object shapes give the JS JIT exactly what it likes.
- **Snappy builds that feel like raw JS**: embedded [mu](https://github.com/0x000000000000000000001/mu) frontend, parallel workers (`--jobs`), and persistent binary early-cutoff caching deliver sub-second incremental rebuilds (`~0.18 s` `--dev` / `~0.25 s` release single-file entry edits across `b8x`'s 2,711 modules) and fast cold builds (`3.17 s` `--dev` / `4.68 s` release on `b8x` vs `25.92 s` for `purs`).
- **Drop-in replacement for `purs` (+ `purs-backend-es`)**: zero library ports, zero `spago.yaml` rewrites, zero GHC/`purs` installation.
- **First-class JavaScript & web DX**: standard ES2022+ modular ESM output (compatible with Vite, esbuild, Rollup, browsers, Node.js, Bun, and Deno), `--bundle-only` single-file output, Source Maps v3 (`--source-maps`) for clean stack traces and debugger stepping, and `--watch` mode.
- **Exact PureScript semantics**: wrapping 32-bit `Int`, IEEE-754 `Number` (`NaN`, `-0.0`, `±Infinity`), UTF-16 `String`/`Char` (including lone surrogates), lazy replayable `Effect` and `ST`, and strict evaluation order.
- **100% PureScript toolchain**: `purjs` itself (including `mu` and our TAST fork of PBO) is written in PureScript and compiled to a single native binary via [purust](https://github.com/0x000000000000000000001/purust), with an optional Node.js host fallback (`bin/purjs.js`).
- **Thoroughly tested**: validated by `307/307` upstream PureScript `tests/passing/` fixtures (Node + Bun, modular + bundle, release + `--dev`), 36 official Registry library suites, real-world `b8x` (2,711 modules), golden/unit/multi-type/FFI-fallback tests, JS/Native output-identity parity, CI benchmark guardrails, and runnable example apps ([Quality record](docs/quality.md) · [Publication scope](docs/publication-scope.md)).

## Standard JavaScript FFI & interoperability

Write ordinary PureScript ES module FFI in a `.js` file beside your `.purs` module, **100% identical to `purs`**, with full access to Node.js built-ins, npm packages, and browser APIs:

```purescript
-- src/Greet.purs
module Greet where

import Effect (Effect)
import Effect.Aff (Aff)
import Effect.Aff.Compat (EffectFnAff, fromEffectFnAff)

foreign import greet :: String -> String
foreign import sha256Hex :: String -> String
foreign import logLine :: String -> Effect Unit
foreign import fetchBodyImpl :: String -> EffectFnAff { body :: String, status :: Int }

fetchBody :: String -> Aff { body :: String, status :: Int }
fetchBody url = fromEffectFnAff (fetchBodyImpl url)
```

```js
// src/Greet.js
import { createHash } from "node:crypto";

export const greet = name => "Hello from " + name;

export const sha256Hex = input =>
  createHash("sha256").update(input).digest("hex");

export const logLine = msg => () => {
  console.log(msg);
};

export const fetchBodyImpl = url => (onError, onSuccess) => {
  const ac = new AbortController();
  fetch(url, { signal: ac.signal })
    .then(async res => ({ body: await res.text(), status: res.status }))
    .then(onSuccess, onError);
  return (_err, _onCancelErr, onCancelOk) => {
    ac.abort();
    onCancelOk();
  };
};
```

**Good to know about FFI & runtime representation:**

- **Contractual FFI intrinsics (zero lock-in):** when a known Registry `.js` module matches its verified SHA-256 contract, `purjs` may replace hot calls with specialized inline JS loops. If you fork, patch, or replace that `.js` file, the hash mismatch automatically falls back to calling your `.js` module verbatim.
- **Monomorphic ADT layout (same as `purs-backend-es`):** for V8 hidden-class and JSC structure performance, `purjs` represents ADTs as compact tagged plain objects (`{ tag, _1, ... }`) and integer enum tags rather than legacy `purs` class constructors (`instanceof` / `.value0`). As in `purs-backend-es`, pass PureScript constructors or case helpers into FFI rather than inspecting internal ADT fields directly (see [Runtime ABI & FFI](docs/ffi-contract.md)).
- **Modular ESM vs `--bundle-only`:** modular ESM (`output/<Module>/index.js`) preserves npm package imports so Vite, esbuild, Node.js, Bun, Deno, or browsers resolve them natively. `--bundle-only` merges PureScript and local `.js` FFI modules into one standalone `output/<Main>/main.bundle.mjs` while preserving external `node:*` / bare npm specifiers.

See [Hello FFI](examples/hello-ffi/README.md), [npm FFI](examples/npm-ffi/README.md), and [Browser demo](examples/browser-demo/README.md).

## Guides

| I want to… | Read |
| --- | --- |
| Build my first app (`purjs init`, Spago, modular vs bundle) | [Quickstart](docs/quickstart.md) |
| Migrate an existing `purs` or `purs-backend-es` project | [Migration guide](docs/migration.md) |
| Understand FFI contracts, Runtime ABI, and npm/bundler integration | [FFI & Runtime ABI](docs/ffi-contract.md) · [Deployment (Node, Bun, Deno, browsers)](docs/deployment.md) |
| Browse runnable examples | [Hello World](examples/hello-world/README.md) · [Hello FFI](examples/hello-ffi/README.md) · [npm FFI](examples/npm-ffi/README.md) · [Task list API](examples/task-list-api/README.md) · [Browser demo](examples/browser-demo/README.md) ([all](examples/README.md)) |
| Look up CLI flags (`--bundle-only`, `--source-maps`, `--dev`, `--watch`, `--jobs`) | [CLI reference](docs/cli.md) · [Nix guide](docs/nix.md) |
| Check limitations or diagnose an error | [Limitations](docs/limitations.md) · [Troubleshooting & FAQ](docs/troubleshooting.md) |
| Understand quality, releases, or compiler internals | [Quality record](docs/quality.md) · [Architecture](docs/architecture.md) · [All docs](docs/index.md) |

## Editor and LSP

`purjs` does **not** replace your editor's LSP or duplicate [`purescript-language-server`](https://github.com/nwolverson/purescript-language-server) (`purs ide`) or [Iris](https://github.com/purefunctor/purescript-iris) (`purescript-analyzer`). Keep using `purs ide` or `iris` in VS Code, Cursor, Neovim, Emacs, Helix, or Zed.

- **Clean coexistence in `output/`:** `purjs` ignores upstream non-TAST `corefn.json` files automatically so your LSP and `purjs` coexist cleanly in `output/` (or pass `--output <dir>` to isolate generated JS and caches in a separate build directory).
- **Build loop while editing:** run `purjs --dev --watch --source-maps --main Main` in a terminal, or wire `purjs` directly as your LSP build command (`purjs` emits `purs`-compatible `--json-errors` diagnostics):

```json
{
  "purescript.buildCommand": "purjs --dev --json-errors --main Main"
}
```

## Development

```bash
git clone https://github.com/0x000000000000000000001/purjs.git && cd purjs
# git checkout <tag-or-commit>   # Optional: pin a specific version
npm ci                           # Install dev tools (spago, esbuild, prettier, purs-tidy)
npm run build                    # Build the JS host (bin/purjs.js)
npm run build:native             # Autonomous native binary (via purust + Rust)
npm run test:codegen             # Run CLI, multi-type, FFI fallback, TAST, JsPass, and printer tests
npm run test:golden              # Verify byte-for-byte golden JS output
npm run test:passing             # Run 307/307 upstream PureScript passing tests (Node + Bun)
npm run test:libraries           # Run official PureScript Registry library suites
```

Contributions are very welcome (**AI-assisted contributions accepted**). See [development](docs/development.md), [contributing](CONTRIBUTING.md), [testing](docs/testing.md), [source manifest](bootstrap-sources.json), and [changelog](CHANGELOG.md).

## Credits and license

Built on [mu](https://github.com/0x000000000000000000001/mu) and [Arista's purescript-backend-optimizer](https://github.com/aristanetworks/purescript-backend-optimizer), compiled natively via [purust](https://github.com/0x000000000000000000001/purust), and inspired by [purescript](https://github.com/purescript/purescript), [purescript-iris](https://github.com/purefunctor/purescript-iris), [gopurs](https://github.com/0x000000000000000000001/gopurs), and [phpurs](https://github.com/0x000000000000000000001/phpurs).

[MIT license](LICENSE) · [NOTICE](NOTICE) · [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) · [SECURITY.md](SECURITY.md) · [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md)
