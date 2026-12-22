# Examples

Self-contained PureScript projects targeting **ES2022+ JavaScript** (Node.js 20+, Bun, Deno, and browsers) that compile and run with `purjs` (zero `purs`, zero `purjs-*` library forks).

Want to scaffold a fresh project right now? Run `purjs init hello` (see the [Quickstart](../docs/quickstart.md)).

| Example | What it demonstrates |
| --- | --- |
| [hello-world](hello-world/README.md) | Minimal PureScript ADT and tail-recursive `fib` loop compiled to modular ESM or single-file bundle with zero dependencies. |
| [hello-ffi](hello-ffi/README.md) | Standard PureScript `.js` FFI modules beside `.purs` files, records, curried functions, and lazy `Effect`. |
| [npm-ffi](npm-ffi/README.md) | Importing Node.js built-ins (`node:crypto`, `node:url`) and ESM packages from standard `.js` FFI files in both modular and `--bundle-only` modes. |
| [task-list-api](task-list-api/README.md) | Complete HTTP JSON API with PureScript routing/ADTs, JSON file persistence, graceful `SIGTERM` shutdown, and automated end-to-end tests. |
| [browser-demo](browser-demo/README.md) | Pure PureScript counter compiled directly to standard browser ESM (`<script type="module">`) with zero bundler required. |
