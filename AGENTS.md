# Development Guide

## Repository Layout

- `Leanclove.lean`: umbrella module re-exporting all public library submodules.
- `Leanclove/Seq.lean`: finite list operations, tail-recursive `@[csimp]` runtime equivalents, and sequence laws.
- `Leanclove/Map.lean`: `Std.HashMap` operations, grouping, frequency counting, and map laws.
- `Leanclove/Function.lean`: function combinators and pointwise/extensional laws.
- `Leanclove/Str.lean`: string operations with literal separators, in-place `@[csimp]` runtime equivalents, and character-list laws.
- `Leanclove/Set.lean`: `Std.HashSet` operations and membership laws.
- `Leanclove/Transducer.lean`: composable transducers over finite lists and equivalence to eager pipelines.
- `LeancloveTest.lean`: compile-time `#guard` tests (including 100,000-element stack-safety checks) and theorem regression `example` blocks run by `lake test`.
- `audit/`: separate Lake package that runs `leanassay` (`#assay`) mutation checks. `audit/Audit/Spec/*.lean` holds `Int` instances of the public functions with the library laws they must satisfy, and `audit/Audit/*.lean` holds the `#assay` commands.
- `scripts/consumer-check.sh`: builds and runs a temporary Lake package that requires `leanclove` by path.
- `lakefile.toml`: Lake package metadata, `autoImplicit = false`, and `Leanclove` library globs (`Leanclove`, `Leanclove.+`).
- `lean-toolchain`: pinned Lean compiler version (`leanprover/lean4:v4.35.0`), verified against `pkgs.lean4` in `flake.nix`, and against `audit/lean-toolchain` by `make toolchain-check`.
- `leankeel.toml`: six `deny` rules (`hasSorry`, `leankeel.customAxiom`, `leankeel.nonStandardAxiom`, `leankeel.unsafeDecl`, `leankeel.externDecl`, `leankeel.implementedBy`). `leankeel.nonStandardAxiom` permits `propext`, `Classical.choice`, and `Quot.sound`; `Std.HashMap` depends on `Classical.choice`.
- `Makefile`: unified verification targets (`check`, `verify`, `format`, `format-check`, `toolchain-check`, `build`, `lint`, `test`, `consumer-check`, `audit`).
- `flake.nix` and `flake.lock`: Nix development shell, `treefmt` (`nixfmt` for `*.nix`), `packages.default` (the library with its Lake build outputs in `.lake/build`), and `checks.default` (`make verify` in the sandbox).
- `.github/workflows/ci.yml`: CI workflow on `ubuntu-latest` for pushes to `master` and pull requests. The `audit` job uses the `audit` development shell in `flake.nix`, which leaves out `leankeel` and `treefmt`.
- `.github/workflows/ci-macos.yml`: the same checks except `make audit` on `macos-15`, weekly and on manual dispatch.
- `.github/workflows/actions.lock`: pinned action commit lockfile.

## Verification Commands

Run all checks inside the Nix development shell before committing:

```sh
nix flake check --no-build
nix develop -c make check
nix build --no-link
```

Individual `Makefile` targets (run via `nix develop -c make <target>`):

- `make format`: format `*.nix` files with `treefmt`.
- `make format-check`: run `treefmt --ci` and `git diff --check`.
- `make toolchain-check`: verify that `lean --version` matches `lean-toolchain` and that `audit/lean-toolchain` is identical.
- `make build`: run `lake build --wfail Leanclove LeancloveTest`.
- `make lint`: run `leankeel` against `Leanclove.lean`, `Leanclove`, and `LeancloveTest.lean`.
- `make test`: run `lake test`.
- `make consumer-check`: run `scripts/consumer-check.sh`.
- `make verify`: run `toolchain-check`, `lint`, `test`, and `consumer-check`.
- `make check`: run `format-check` and `verify`.
- `make audit`: run `lake -d audit build --wfail`. It downloads `leanassay` and takes several minutes; `make check` does not run it, while CI runs it in the `audit` job on `ubuntu-latest`. Run it locally after changing a public function or theorem.

Whenever `.github/workflows/*.yml` `uses:` entries change, update `.github/workflows/actions.lock` with `gh actions-lock --no-interactive` and verify with `gh actions-lock --verify`.

## Conventions for Adding or Updating Public APIs

1. Keep the core library free of external Lake dependencies (`Std` and `Init` only; avoid umbrella `import Std` when a specific submodule or `Init` suffices).
2. Keep `autoImplicit = false` in `lakefile.toml` and declare all universe and type variables explicitly.
3. When adding a new submodule `Leanclove/<Name>.lean`, import it in `Leanclove.lean` so `import Leanclove` covers it.
4. Provide an English `/-- ... -/` docstring on every public `def`, noting boundary behavior (`[]`, `0`, duplicate keys, non-lawful `BEq`) and differences from Clojure.
5. Keep recursive list builders stack-safe on large inputs: retain a clear structural or well-founded public definition for proofs and attach a `private` tail-recursive helper via `@[csimp]` before downstream callers in the same file.
6. Prove universal laws that pin down output values (not only lengths), `@[simp]` base/step reductions, and non-`simp` bridge lemmas to underlying `List` or `Std.HashMap` operations.
7. Add boundary `#guard` checks and theorem `example` tests in `LeancloveTest.lean`, and keep all modules clean under `--wfail` and `leankeel.toml`.
8. Add an instance and its laws to `audit/Audit/Spec/`, an `#assay` command to `audit/Audit/`, and keep `make audit` free of warnings.
9. State map laws under `[EquivBEq κ] [LawfulHashable κ]`, and mark a name `protected` when it would shadow a root name such as `some` under `open Leanclove`.
