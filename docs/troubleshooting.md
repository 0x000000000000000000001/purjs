# Troubleshooting & FAQ

## `no spago.yaml, --sources, or pre-generated output/ found`

Run `purjs` from the root of a Spago project (where `spago.yaml` lives), pass `--sources "src/**/*.purs"`, or run `purjs init my-app` to create a starter project.

## Missing Registry packages (`UnknownModule` or missing `.spago/`)

`purjs` reads installed Registry packages from `.spago/` and `spago.lock` without contacting the network itself. Run once:

```bash
spago fetch
```

Then run `purjs --main Main`.

## Legacy `.js` FFI fails with `undefined` on `.value0` or `instanceof`

`purjs` (like `purs-backend-es`) represents ADTs as plain monomorphic objects (`{ tag, _1, ... }`) and raw integer enum tags rather than legacy ES6 class instances. Update the `.js` FFI to receive PureScript constructors or matchers as function arguments instead of inspecting internal ADT fields (see [FFI & Runtime ABI](ffi-contract.md)).

## Cross-FFI identifier collisions or CommonJS `require` in `--bundle-only`

`purjs --bundle-only` scopes static ES `import` bindings automatically, but does not rewrite CommonJS `require`, dynamic relative `import()`, or `export * from` barrels. Emit default modular ESM (`purjs --main Main`) and bundle with `esbuild`, Vite, or Rollup (see [Deployment](deployment.md)).

## `RangeError: Maximum call stack size exceeded` on deeply recursive non-TCO code

`purjs` compiles self-recursive and mutually recursive tail calls into `while` loops, so tail-recursive PureScript code uses constant stack space. For genuinely non-tail-recursive algorithms over deep trees (4,000+ levels), increase V8's stack limit:

```bash
node --stack-size=4096 output/Main/main.mjs
```

## Suspected stale incremental cache

If you ever suspect a cache mismatch, force a clean uncached build and compare outputs:

```bash
purjs --no-cache --force-build --main Main
```

If `--no-cache` produces different output from a cached build, please open an issue with a minimal reproduction.

## Coexisting with `purs ide` in `output/`

`purjs` automatically ignores upstream non-TAST `corefn.json` files emitted by `purs ide`. If you want complete directory isolation between `purs ide` and `purjs`, pass `--output build`.

