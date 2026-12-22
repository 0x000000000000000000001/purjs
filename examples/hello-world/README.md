# hello-world

Minimal PureScript program compiled to optimized ES2022+ JavaScript with `purjs`. Uses zero Spago dependencies and zero npm packages.

## Run

```bash
purjs --main Main && node output/Main/main.mjs
```

Or as a single self-contained ESM file:

```bash
purjs --main Main --bundle-only && node output/Main/main.bundle.mjs
```

Expected output:

```text
Hello from purjs!
fib(35) = 9227465
```
