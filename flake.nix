{
  description = "purjs, a super-optimized PureScript to ES2022+ JavaScript compiler backend";

  inputs = {
    nixpkgs.url = "github:nixos/nixpkgs/nixpkgs-unstable";

    flake-compat = {
      url = "github:edolstra/flake-compat";
      flake = false;
    };

    purescript-overlay = {
      url = "github:thomashoneyman/purescript-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };

    mkSpagoDerivation = {
      url = "github:jeslie0/mkSpagoDerivation";
      inputs.nixpkgs.follows = "nixpkgs";
      inputs.ps-overlay.follows = "purescript-overlay";
    };

    # Keep these source dependencies aligned with tools/check/toolchain.json.
    pbo = {
      url = "github:0x000000000000000000001/purescript-backend-optimizer/a9956e7987bdddc73ec11586b6e8ceca64e4f273";
      flake = false;
    };

    mu = {
      url = "github:0x000000000000000000001/mu/478463ad9b3d5702130b385620ed957a28073a28";
      flake = false;
    };
  };

  outputs = { self, nixpkgs, pbo, mu, ... }@inputs:
    let
      supportedSystems = [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" ];
      forAllSystems = nixpkgs.lib.genAttrs supportedSystems;
      nixpkgsFor = forAllSystems (system:
        import nixpkgs {
          inherit system;
          overlays = builtins.attrValues self.overlays;
        });
    in
    {
      overlays = {
        purescript = inputs.purescript-overlay.overlays.default;
        spago = inputs.mkSpagoDerivation.overlays.default;
      };

      packages = forAllSystems (system:
        let
          pkgs = nixpkgsFor.${system};
          version = "1.0.0";

          purjs = pkgs.mkSpagoDerivation {
            pname = "purjs";
            inherit version;
            src = ./.;
            spagoYaml = ./spago.yaml;
            spagoLock = ./spago.lock;

            preBuild = ''
              substituteInPlace spago.yaml spago.lock \
                --replace-fail '../purescript-backend-optimizer-purjs' '${pbo}' \
                --replace-fail '../mu-purjs' '${mu}'
            '';

            nativeBuildInputs = [
              pkgs.purs-bin.purs-0_15_16
              pkgs.spago-unstable
              pkgs.esbuild
              pkgs.makeWrapper
            ];

            buildPhase = ''
              spago build -p purjs
              ${pkgs.esbuild}/bin/esbuild output/Main/index.js \
                --bundle --platform=node --format=cjs --outfile=purjs-backend.cjs
            '';

            installPhase = ''
              mkdir -p $out/libexec/purjs $out/bin
              cp purjs-backend.cjs $out/libexec/purjs/purjs-backend.cjs
              cat > $out/libexec/purjs/purjs.js <<'EOF'
              #!/usr/bin/env node
              const crypto = require('node:crypto');
              const fs = require('node:fs');
              const path = require('node:path');
              const bundlePath = path.join(__dirname, 'purjs-backend.cjs');
              const backend = crypto
                .createHash('sha256')
                .update(fs.readFileSync(bundlePath))
                .digest('hex');
              require(bundlePath).mainWithToolchain({
                purjsVersion: '${version}',
                pboVersion: 'nix-' + backend,
                backend,
                nodeVersion: process.versions.node,
                v8Version: process.versions.v8,
                platform: process.platform,
                arch: process.arch,
              })();
              EOF
              makeWrapper ${pkgs.nodejs-slim}/bin/node $out/bin/purjs \
                --add-flags "--stack-size=4096" \
                --add-flags "$out/libexec/purjs/purjs.js"
            '';

            meta = {
              description = "Super-optimized PureScript to ES2022+ JavaScript compiler backend";
              homepage = "https://github.com/0x000000000000000000001/purjs";
              mainProgram = "purjs";
            };
          };
        in
        {
          inherit purjs;
          default = purjs;
        });

      apps = forAllSystems (system:
        let
          app = {
            type = "app";
            program = "${self.packages.${system}.default}/bin/purjs";
            meta.description = "Super-optimized PureScript to ES2022+ JavaScript compiler backend";
          };
        in
        {
          purjs = app;
          default = app;
        });

      checks = forAllSystems (system:
        let
          pkgs = nixpkgsFor.${system};
        in
        {
          build = self.packages.${system}.default;

          smoke = pkgs.runCommand "purjs-smoke" { } ''
            ${self.packages.${system}.default}/bin/purjs --version > version.log
            grep -q 'purjs 1.0.0' version.log
            ${self.packages.${system}.default}/bin/purjs --help > help.log
            grep -q 'Usage:' help.log
            if ${self.packages.${system}.default}/bin/purjs --from-corefn --output missing-corefn 2> err.log; then
              echo "expected nonzero exit for missing typed CoreFn input" >&2
              exit 1
            fi
            grep -q 'missing-corefn' err.log
            touch $out
          '';
        });

      devShells = forAllSystems (system:
        let
          pkgs = nixpkgsFor.${system};
        in
        {
          default = pkgs.mkShell {
            name = "purjs";
            packages = [
              pkgs.purs-bin.purs-0_15_16
              pkgs.spago-unstable
              pkgs.purs-tidy
              pkgs.purescript-language-server
              pkgs.esbuild
              pkgs.nodejs
              pkgs.nixpkgs-fmt
            ];
          };
        });

      formatter = forAllSystems (system: nixpkgsFor.${system}.nixpkgs-fmt);
    };
}
