{
  description = "leanclove: Clojure core functions with Lean proofs";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    flake-parts.url = "github:hercules-ci/flake-parts";
    treefmt-nix.url = "github:numtide/treefmt-nix";
    leankeel.url = "github:conao3/rust-leankeel/a5815bf6a1432902444e14514e26b9421ea0a1f0";
    leankeel.inputs.nixpkgs.follows = "nixpkgs";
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
        {
          packages.default = pkgs.stdenv.mkDerivation {
            pname = "leanclove";
            version = "0.1.0";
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
              pkgs.lean4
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
          };

          treefmt = {
            projectRootFile = "flake.nix";
            programs.nixfmt.enable = true;
          };

          devShells.default = pkgs.mkShell {
            packages = [
              pkgs.lean4
              inputs.leankeel.packages.${system}.default
              config.treefmt.build.wrapper
            ];
          };
        };
    };
}
