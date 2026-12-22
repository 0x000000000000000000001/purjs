# browser-demo

Zero-bundler ES2022+ PureScript browser example. Because `purjs` emits standard ES modules (`output/Main/index.js`) or a single self-contained ES module (`output/Main/main.bundle.mjs`), browsers load it directly via `<script type="module">` with zero Webpack, Vite, or Rollup configuration required.

## Build and serve

```bash
cd examples/browser-demo
purjs --main Main --bundle-only
python3 -m http.server 8000
```

Then open `http://127.0.0.1:8000` in your browser.
