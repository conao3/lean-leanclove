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
        in
        {
          packages.default = pkgs.stdenv.mkDerivation {
            pname = "leanclove";
            inherit (lakeMeta) version;
            src = pkgs.lib.fileset.toSource {
              root = ./.;
              fileset = pkgs.lib.fileset.unions [
                ./lakefile.toml
                ./lake-manifest.json
                ./lean-toolchain
                ./Leanclove.lean
                ./Leanclove
                ./LeancloveTest.lean
                ./LeancloveAudit.lean
                ./Makefile
                ./leankeel.toml
                ./LICENSE
              ];
            };
            nativeBuildInputs = [
              checkedLean4
              inputs.leankeel.packages.${system}.default
            ];
            buildPhase = ''
              runHook preBuild
              export HOME="$TMPDIR"
              make audit
              runHook postBuild
            '';
            installPhase = ''
              runHook preInstall
              mkdir -p "$out"
              cp -r Leanclove.lean Leanclove lakefile.toml lake-manifest.json lean-toolchain LICENSE "$out/"
              cp -r .lake/build "$out/build"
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
        };
    };
}
