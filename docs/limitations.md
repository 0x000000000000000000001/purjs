# Limitations

`purjs` aims to be completely transparent about its current boundaries and design trade-offs.

## 1. Legacy `.js` FFI inspecting internal ADT fields

Like `purs-backend-es` (Arista), `purjs` represents ADTs as compact plain objects (`{ tag, _1, ... }`) and raw integer enum tags (`0`, `1`, ...) rather than legacy `purs` class constructors (`new Just(x)`).

- Any third-party `.js` FFI file that accesses `x.value0`, `x.value1`, or `x instanceof SomeConstructor` directly will not match this representation.
- All official PureScript Registry packages pass PureScript constructors or case helpers into FFI and work out of the box.
- For custom legacy FFI, pass constructors/eliminators from PureScript (see [FFI & Runtime ABI](ffi-contract.md)).

## 2. `--bundle-only` and complex `.js` FFI

`purjs --bundle-only` merges all PureScript modules and local `.js` FFI files into one standalone `output/<Main>/main.bundle.mjs`, hoisting static ES `import` statements to the top under module-scoped aliases.

It is intentionally a lightweight compiler bundler, not a full npm bundler:

- **Supported in `--bundle-only`:** standard ES `import` statements (default, named, namespace, side-effect, multiline) referencing `node:*` built-ins or external npm packages, plus local pure ES exports.
- **Use modular ESM + `esbuild` / Vite / Rollup instead when:** a `.js` FFI file uses CommonJS `require(...)`, dynamic `import(...)` of relative sibling JS files, re-export barrels (`export * from "..."`), `import.meta.url` relative asset loading, or you need browser bundling of third-party `node_modules` packages with minification and code splitting.

## 3. Source maps in `--bundle-only`

`--source-maps` currently emits ECMA-426 Source Maps v3 (`index.js.map`) for modular ESM output (`output/<Module>/index.js`). Single-file `--bundle-only` output does not yet emit a merged bundle `.map` file; for bundled browser apps with source maps, emit modular ESM with `--source-maps` and feed `output/` into `esbuild`, Vite, or Rollup.

## 4. Platform targets for prebuilt native binaries

Prebuilt autonomous native binaries are built and attested for Tier-1 targets:

- `linux-amd64`
- `linux-arm64`
- `darwin-arm64`

Other platforms (including Windows and x86_64 macOS) can run the identical compiler via the npm Node.js host (`bin/purjs.js`, byte-for-byte identical output) on Node.js 20+.

## 5. Non-LSP scope

`purjs` is a compiler, not a language server. Keep using `purescript-language-server` (`purs ide`) or `purescript-analyzer` (`iris`) for editor completions, hover types, and go-to-definition (see [Migration guide](migration.md#coexisting-with-purs-ide-or-iris-in-your-editor)).

