# Publication scope

<!-- purjs:identity:start -->
| Item | Source of truth |
| --- | --- |
| Package | `@keywinf/purjs` (CLI `purjs`) |
| Documentation target | `1.0.0`, the version in this checkout |
| Published release | [Latest GitHub release](https://github.com/0x000000000000000000001/purjs/releases/latest) |
| npm registry | [Current npm versions](https://www.npmjs.com/package/@keywinf/purjs?activeTab=versions) |
| Source version | [`package.json`](../package.json) |
| Versioning | [Semantic Versioning 2.0.0](https://semver.org/) |
| Version tag | `v1.0.0` (annotated tag, SHA-256 checksums, GitHub build provenance) |
<!-- purjs:identity:end -->

## Supported release targets

- **Tier-1 native binaries** (built, smoke-tested, SHA-256 checksummed, and provenance-attested in CI):
  - `linux-amd64` (`ubuntu-24.04`)
  - `linux-arm64` (`ubuntu-24.04-arm`)
  - `darwin-arm64` (`macos-15`)
- **Cross-platform JS host (`npm` package `@keywinf/purjs`):** runs on Node.js 20+ on Linux, macOS, and Windows, emitting byte-for-byte identical JS output to the native binary.
- **Nix flake (`flake.nix`):** supports `x86_64-linux`, `aarch64-linux`, and `aarch64-darwin`.

## Compatibility policy (SemVer 2.0.0)

- **Patch releases (`1.x.y`):** bug fixes, codegen/JIT performance improvements preserving PureScript semantics, and documentation updates.
- **Minor releases (`1.x.0`):** backward-compatible CLI flags, new optimization passes, and expanded FFI intrinsics (with SHA-256 fallback).
- **Major releases (`2.0.0`):** breaking CLI changes or incompatible runtime ABI changes.
- **Cache format:** persistent caches under `output/.purjs-cache` and `output/.mu-cache` are version-keyed and safely self-invalidate across compiler upgrades.

## Release & provenance workflow

1. Tagging `vX.Y.Z` (or `vX.Y.Z-rc.N`) triggers `.github/workflows/release.yml`, building all three Tier-1 native binaries and the npm tarball, running `release-smoke.mjs`, `examples/task-list-api/test.mjs`, and JS == Native byte-for-byte identity checks, generating SHA-256 checksums and GitHub build provenance attestations (`actions/attest-build-provenance@v2`), and uploading a **draft** GitHub Release.
2. After manual review of the draft release, `.github/workflows/publish.yml` (`workflow_dispatch`) verifies all provenance attestations and SHA-256 checksums, publishes the reviewed npm tarball via OIDC Trusted Publishing (`--tag next` for `-rc.*`, `--tag latest` for stable), compares the registry tarball byte-for-byte against the attested artifact, smoke-tests it, and promotes the GitHub Release from draft to published.

