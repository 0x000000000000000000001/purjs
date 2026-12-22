# hello-ffi

Demonstrates standard PureScript JavaScript FFI modules with `purjs`:

- Zero-fork ES module `.js` files placed beside `.purs` modules
- PureScript records mapped directly to plain JS objects
- Reserved JS keyword exports (`export { _default as default }`)
- Pure multi-argument functions and lazy `Effect Unit` thunks

## Run

```bash
purjs --main Main && node output/Main/main.mjs
```

Or single-file bundle:

```bash
purjs --main Main --bundle-only && node output/Main/main.bundle.mjs
```

Expected output:

```text
default: purjs (v1)
updated: purjs-es2022 (v2)
sum: 42
```
