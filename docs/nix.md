# Nix guide

`purjs` provides both a Nix flake ([`flake.nix`](../flake.nix)) and a legacy compatibility wrapper ([`shell.nix`](../shell.nix)) for reproducible builds and development environments on `x86_64-linux`, `aarch64-linux`, and `aarch64-darwin`.

## Run without installing

```bash
nix run github:0x000000000000000000001/purjs -- --version
```

Pin a specific release tag:

```bash
nix run github:0x000000000000000000001/purjs/v1.0.0 -- --version
```

## Build from a local checkout

```bash
nix build .#default
./result/bin/purjs --version
```

Run the Nix flake smoke checks:

```bash
nix flake check
```

## Development shell

Enter a shell with `purs`, `spago`, `purs-tidy`, `purescript-language-server`, `esbuild`, `nodejs`, and `nixpkgs-fmt`:

```bash
nix develop
```

Non-flake Nix users can use:

```bash
nix-shell
```

## Source pins

`flake.nix` pins the `purescript-backend-optimizer` (TAST fork) and `mu` inputs to the exact commits listed in [`tools/check/toolchain.json`](../tools/check/toolchain.json) and [`bootstrap-sources.json`](../bootstrap-sources.json). `npm run check:toolchain` verifies that `flake.nix`, `spago.yaml`, `bootstrap-sources.json`, and `.github/workflows/check.yml` stay synchronized.

