# Quickstart

`purjs` compiles PureScript source files directly into super-optimized ES2022+ JavaScript without installing `purs`, GHC, or forked PureScript packages.

## 1. Install `purjs`

Install (or update) the standalone native binary (Linux amd64, Linux arm64, or macOS arm64; SHA-256 verified automatically):

```bash
curl -fsSL https://raw.githubusercontent.com/0x000000000000000000001/purjs/main/install.sh | sh
```

Verify the installation:

```bash
purjs --version
```

You can also install into a temporary directory without touching your `PATH` (see the "Try it and delete it" section in the [README](../README.md)) or use the Node.js host via npm (`npm install --save-dev --save-exact --ignore-scripts @keywinf/purjs`).

## 2. Create a starter project

```bash
purjs init hello
cd hello
purjs --main Main
node output/Main/main.mjs
```

`purjs init` creates a minimal `spago.yaml`, `src/Main.purs`, and `src/Main.js` with zero external downloads needed for a pure hello world.

## 3. Compile an existing Spago project

In any existing PureScript repository using `spago.yaml` (Spago Next / Registry packages):

```bash
spago fetch                                                          # Populate .spago/ and spago.lock once
purjs --main Main && node output/Main/main.mjs                       # Release modular ESM (default)
purjs --dev --watch --source-maps --main Main                        # Fast incremental dev loop with Source Maps v3
purjs --main Main --bundle-only && node output/Main/main.bundle.mjs  # Single-file self-contained bundle
```

Zero changes to `spago.yaml`, zero `extraPackages` overrides, and zero edits to your existing `.js` FFI files are needed.

## 4. Run on Node.js, Bun, Deno, or browsers

The emitted code is standard ES2022+ ESM:

```bash
node output/Main/main.mjs
bun output/Main/main.mjs
deno run --allow-all output/Main/main.mjs
```

For browser apps, point Vite, esbuild, Rollup, or `<script type="module">` directly at `output/<Main>/index.js` or `output/<Main>/main.mjs` (see [Deployment](deployment.md) and [Browser demo](../examples/browser-demo/README.md)).

## Next steps

- [Migration guide](migration.md)
- [CLI reference](cli.md)
- [FFI & Runtime ABI](ffi-contract.md)

