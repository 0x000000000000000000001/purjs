# Deployment (Node.js, Bun, Deno, and browsers)

`purjs` emits standard ES2022+ ECMAScript modules (`import` / `export`) with zero runtime dependencies.

## Emission modes

| Mode | Flag | Output | Best for |
| --- | --- | --- | --- |
| Modular ESM (default) | *(none)* | `output/<Module>/index.js` + `output/<Main>/main.mjs` | Node.js, Bun, Deno, Vite, esbuild, Rollup, libraries, fast incremental builds |
| Single-file bundle | `--bundle-only` | `output/<Main>/main.bundle.mjs` | Standalone CLI tools, scripts, serverless functions, zero-bundler deploys |
| Both | `--bundle` | Both modular ESM and `main.bundle.mjs` | Dual-artifact CI verification or shipping both formats |

## Node.js 20+

```bash
purjs --main Main
node output/Main/main.mjs
```

Enable Source Maps v3 for `.purs` file and line numbers in stack traces:

```bash
purjs --main Main --source-maps
node --enable-source-maps output/Main/main.mjs
```

If you run deeply recursive non-tail-call PureScript workloads (for example deep AST folding on 4,000+ node trees), you can raise V8's stack limit with `node --stack-size=4096 output/Main/main.mjs`.

## Bun and Deno

Both Bun and Deno execute `purjs` modular ESM and single-file bundles directly:

```bash
bun output/Main/main.mjs
bun output/Main/main.bundle.mjs

deno run --allow-all output/Main/main.mjs
```

## Browsers (Vite, esbuild, Rollup, or native `<script type="module">`)

For browser applications using Vite, esbuild, or Rollup:

1. Compile with default modular ESM (`purjs --main Main` or `purjs --dev --watch --source-maps --main Main`).
2. Import `./output/Main/index.js` from your frontend entry point or HTML file.
3. Let Vite / esbuild / Rollup resolve third-party npm packages imported by your `.js` FFI modules, tree-shake, minify, and code-split.

For zero-bundler static pages (without third-party bare npm specifiers), you can also serve `output/Main/main.bundle.mjs` directly via `<script type="module" src="./output/Main/main.bundle.mjs"></script>` (see [Browser demo](../examples/browser-demo/README.md)).

## Using npm packages in `.js` FFI

- **Modular ESM (`output/<Module>/index.js`):** external `import` statements inside `<Module>.js` are preserved verbatim so Node.js, Bun, Vite, esbuild, and Rollup resolve them through `node_modules` normally.
- **`--bundle-only`:** `purjs` hoists static `import` statements from local `.js` FFI files to the top of `main.bundle.mjs` under module-scoped aliases (preventing cross-FFI identifier collisions such as multiple modules importing `Buffer` from `node:buffer`). For complex FFI files using CommonJS `require`, dynamic `import()`, or re-export barrels, emit modular ESM and bundle with `esbuild` or Vite (see [Limitations](limitations.md)).

