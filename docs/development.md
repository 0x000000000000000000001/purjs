# Development guide

## Prerequisites

- **JS host (`bin/purjs.js`):** Node.js 20+ and npm 10+. `spago`, `purs`, `esbuild`, `purs-tidy`, and `prettier` are installed locally via `npm ci`.
- **Native Rust host (`bin/purjs-native`):** Rust/Cargo (stable) and a pinned checkout of [`purust`](https://github.com/0x000000000000000000001/purust) with its `purust-*` support libraries.
- **Sibling compiler inputs:** pinned checkouts of `purescript-backend-optimizer` (TAST fork) and `mu` matching [`tools/check/toolchain.json`](../tools/check/toolchain.json) and [`bootstrap-sources.json`](../bootstrap-sources.json).

## Common commands

```bash
npm ci                       # Install dev dependencies and build bin/purjs.js
npm run build                # Build the bundled Node.js host (bin/purjs.js)
npm run build:native         # Build the autonomous native binary (bin/purjs-native)
npm run format               # Format PureScript (purs-tidy) and JS/JSON/YAML (prettier)
npm run format:check         # Verify formatting without modifying files
npm run check:toolchain      # Verify pinned PBO/mu revisions across config, flake, and CI
npm run check:conventions    # Check module headers, FFI parity (.js/.rs), layer rules, zero em-dashes
npm run check:docs           # Check internal links, anchors, reachability, and prose hygiene
npm run check:version-sync   # Verify package.json version matches code, flake, README, and docs
npm run check:shell          # Parse-check and shellcheck all shell scripts
npm run check                # Run the full local verification suite
```

## Host FFI parity (`.js` and `.rs`)

Every compiler module under `src/` with a `foreign import` must provide BOTH a `.js` companion (for `bin/purjs.js`) and a `.rs` companion (for `bin/purjs-native`). `npm run check:conventions` enforces 1-to-1 `.js`/`.rs` parity, and `tools/check/check-output-identity.mjs hosts` verifies that both hosts produce byte-for-byte identical JavaScript and Source Map outputs.

## Updating golden snapshots

If a compiler change intentionally alters printed JavaScript or Source Map output:

```bash
npm run golden:update
git diff tests/golden/expected/
```

Review the diff carefully and include it in the same pull request.

## Version bumps

Update `version` in `package.json`, then run:

```bash
node tools/docs/sync-docs.mjs
npm run build && npm run build:native
```

This synchronizes `src/Main/Options.purs`, `src/Main/Generate.purs`, `flake.nix`, `README.md`, `docs/quality.md`, and `docs/publication-scope.md`.

