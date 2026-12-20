# Development

- `Leanclove/Seq.lean`: finite sequence operations and laws.
- `Leanclove/Map.lean`: hash-map operations, grouping, and tallying.
- `Leanclove/Function.lean`: function combinators.
- `LeancloveTest.lean`: executable examples checked by `lake test`.

Use the Lean version pinned in `lean-toolchain` and keep the library free of external Lake dependencies.
Use Lean's standard library for existing operations and prove the laws of the public API.
Keep the library, tests and axiom audit under all six deny rules in `leankeel.toml`. Both the dev shell and Nix build run leankeel through `make audit`.
Run `nix develop -c make check` and `nix build` before committing.
