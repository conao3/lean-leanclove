# Development Guide

## Repository Layout

- `Leanclove.lean`: umbrella module re-exporting all public library submodules.
- `Leanclove/Seq.lean`: finite list operations, tail-recursive `@[csimp]` runtime equivalents, and sequence laws.
- `Leanclove/Map.lean`: `Std.HashMap` operations, grouping, frequency counting, and map laws.
- `Leanclove/Function.lean`: function combinators and pointwise/extensional laws.
- `LeancloveTest.lean`: compile-time `#guard` tests (including 100,000-element stack-safety checks) and theorem regression `example` blocks run by `lake test`.
- `LeancloveAudit.lean`: environment-level kernel axiom audit across `Leanclove.*` and `LeancloveTest.*`.
- `lakefile.toml`: Lake package metadata, `autoImplicit = false`, and `Leanclove` library globs (`Leanclove`, `Leanclove.+`).
- `lean-toolchain`: pinned Lean compiler version (`leanprover/lean4:v4.35.0`), verified against `pkgs.lean4` in `flake.nix` and `make toolchain-check`.
- `leankeel.toml`: six `deny` rules (`hasSorry`, `leankeel.customAxiom`, `leankeel.nonStandardAxiom`, `leankeel.unsafeDecl`, `leankeel.externDecl`, `leankeel.implementedBy`).
- `Makefile`: unified verification targets (`check`, `format`, `format-check`, `toolchain-check`, `build`, `lint`, `test`, `audit`).
- `flake.nix` and `flake.lock`: Nix development shell, `treefmt` (`nixfmt` for `*.nix`), and reproducible package derivation.
- `.github/workflows/ci.yml` and `.github/workflows/actions.lock`: GitHub Actions CI workflow and pinned action commit lockfile.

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
- `make toolchain-check`: verify that `lean --version` matches `lean-toolchain`.
- `make build`: run `lake build --wfail Leanclove LeancloveTest`.
- `make lint`: run `leankeel` against `Leanclove.lean`, `Leanclove`, `LeancloveTest.lean`, and `LeancloveAudit.lean`.
- `make test`: run `lake test`.
- `make audit`: run `toolchain-check`, `lint`, `test`, and `lake env lean -DwarningAsError=true LeancloveAudit.lean`.

Whenever `.github/workflows/*.yml` `uses:` entries change, update `.github/workflows/actions.lock` with `gh actions-lock --no-interactive` and verify with `gh actions-lock --verify`.

## Conventions for Adding or Updating Public APIs

1. Keep the core library free of external Lake dependencies (`Std` and `Init` only; avoid umbrella `import Std` when a specific submodule or `Init` suffices).
2. Keep `autoImplicit = false` in `lakefile.toml` and declare all universe and type variables explicitly.
3. When adding a new submodule `Leanclove/<Name>.lean`, import it in `Leanclove.lean` so `import Leanclove` and `LeancloveAudit.lean` cover it.
4. Provide an English `/-- ... -/` docstring on every public `def`, noting boundary behavior (`[]`, `0`, duplicate keys, non-lawful `BEq`) and differences from Clojure.
5. Keep recursive list builders stack-safe on large inputs: retain a clear structural or well-founded public definition for proofs and attach a `private` tail-recursive helper via `@[csimp]` before downstream callers in the same file.
6. Prove universal laws that pin down output values (not only lengths), `@[simp]` base/step reductions, and non-`simp` bridge lemmas to underlying `List` or `Std.HashMap` operations.
7. Add boundary `#guard` checks and theorem `example` tests in `LeancloveTest.lean`, and keep all modules clean under `--wfail`, `leankeel.toml`, and `LeancloveAudit.lean`.
