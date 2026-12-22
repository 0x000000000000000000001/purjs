# Contributing to `purjs`

Contributions (including AI-assisted contributions) are welcome.

## Local setup

```bash
npm ci
npm run build
npm run test:codegen
```

To build the standalone native binary via `purust`:

```bash
npm run build:native
```

## Guidelines

- Keep all optimization passes general, semantics-preserving, and pure.
- Test optimizations across multiple types (`Int`, `Number`, `String`, `Boolean`,
  `Record`, ADT, `newtype`) and IEEE-754 edge cases (`NaN`, `-0.0`, `±Inf`).
- Keep `bin/purjs.js` and `bin/purjs-native` byte-for-byte identical.
- Run `npm run format:check` and `npm run test:codegen` before opening a pull
  request.
