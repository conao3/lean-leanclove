{
  description = "clojure.core functions for Lean 4, with proofs";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    flake-parts.url = "github:hercules-ci/flake-parts";
    treefmt-nix.url = "github:numtide/treefmt-nix";
    treefmt-nix.inputs.nixpkgs.follows = "nixpkgs";
    leankeel.url = "github:conao3/rust-leankeel";
    leankeel.inputs.nixpkgs.follows = "nixpkgs";
    leankeel.inputs.flake-parts.follows = "flake-parts";
    leankeel.inputs.treefmt-nix.follows = "treefmt-nix";
  };

  outputs =
    inputs:
    inputs.flake-parts.lib.mkFlake { inherit inputs; } {
      imports = [ inputs.treefmt-nix.flakeModule ];

      systems = [
        "x86_64-linux"
        "aarch64-darwin"
      ];

      perSystem =
        {
          pkgs,
          config,
          system,
          ...
        }:
        let
          lakeMeta = builtins.fromTOML (builtins.readFile (./. + "/lakefile.toml"));
          toolchainRaw = pkgs.lib.trim (builtins.readFile (./. + "/lean-toolchain"));
          expectedLeanVersion = pkgs.lib.removePrefix "leanprover/lean4:v" toolchainRaw;
          checkedLean4 =
            assert pkgs.lib.assertMsg (
              toolchainRaw == "leanprover/lean4:v${pkgs.lean4.version}"
              && pkgs.lean4.version == expectedLeanVersion
            ) "lean-toolchain (${toolchainRaw}) does not match pkgs.lean4.version (${pkgs.lean4.version})";
            pkgs.lean4;
          librarySources = [
            ./lakefile.toml
            ./lake-manifest.json
            ./lean-toolchain
            ./Leanclove.lean
            ./Leanclove
            ./LICENSE
          ];
          sourceOf =
            files:
            pkgs.lib.fileset.toSource {
              root = ./.;
              fileset = pkgs.lib.fileset.unions files;
            };
        in
        {
          packages.default = pkgs.stdenv.mkDerivation {
            pname = "leanclove";
            inherit (lakeMeta) version;
            src = sourceOf librarySources;
            nativeBuildInputs = [ checkedLean4 ];
            buildPhase = ''
              runHook preBuild
              export HOME="$TMPDIR"
              lake build --wfail Leanclove
              runHook postBuild
            '';
            installPhase = ''
              runHook preInstall
              mkdir -p "$out/.lake"
              cp -r Leanclove.lean Leanclove lakefile.toml lake-manifest.json lean-toolchain LICENSE "$out/"
              cp -r .lake/build "$out/.lake/build"
              runHook postInstall
            '';
            meta = {
              description = "clojure.core functions for Lean 4, with proofs";
              homepage = "https://github.com/conao3/lean-leanclove";
              license = pkgs.lib.licenses.asl20;
              platforms = [
                "x86_64-linux"
                "aarch64-darwin"
              ];
            };
          };

          checks.default = pkgs.stdenv.mkDerivation {
            pname = "leanclove-check";
            inherit (lakeMeta) version;
            src = sourceOf (
              librarySources
              ++ [
                ./LeancloveTest.lean
                ./Makefile
                ./audit/lean-toolchain
                ./leankeel.toml
                ./scripts/consumer-check.sh
              ]
            );
            nativeBuildInputs = [
              checkedLean4
              inputs.leankeel.packages.${system}.default
            ];
            buildPhase = ''
              runHook preBuild
              export HOME="$TMPDIR"
              make verify
              runHook postBuild
            '';
            installPhase = ''
              runHook preInstall
              touch "$out"
              runHook postInstall
            '';
          };

          treefmt = {
            projectRootFile = "flake.nix";
            programs.nixfmt.enable = true;
          };

          devShells.default = pkgs.mkShell {
            packages = [
              checkedLean4
              pkgs.gnumake
              inputs.leankeel.packages.${system}.default
              config.treefmt.build.wrapper
            ];
          };

          # `make audit` needs neither leankeel nor treefmt, so CI skips building them.
          devShells.audit = pkgs.mkShell {
            packages = [
              checkedLean4
              pkgs.gnumake
            ];
          };
        };
    };
}
