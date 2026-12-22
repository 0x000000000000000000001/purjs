# npm-ffi

Demonstrates importing Node.js built-in ES modules (`node:crypto`, `node:url`) from standard PureScript `.js` FFI files in both modular and single-file `--bundle-only` modes.

## Run

```bash
purjs --main Main && node output/Main/main.mjs
```

Or single-file bundle (external `import` declarations are hoisted cleanly with module-scoped aliases):

```bash
purjs --main Main --bundle-only && node output/Main/main.bundle.mjs
```

Expected output:

```text
sha256(purjs) = 560f618872cb8836
host = example.com
```
