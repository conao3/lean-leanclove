<p align="center">
  <img src="docs/assets/banner.png" alt="leanclove: clojure.core functions for Lean 4, with proofs" width="880">
</p>

<p align="center"><strong>clojure.core functions for Lean 4, with proofs</strong></p>

<p align="center">
  <a href="https://github.com/conao3/lean-leanclove/actions/workflows/ci.yml"><img src="https://github.com/conao3/lean-leanclove/actions/workflows/ci.yml/badge.svg?branch=master" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/github/license/conao3/lean-leanclove" alt="License: Apache-2.0"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-v4.35.0-blue" alt="Lean v4.35.0"></a>
  <a href="https://github.com/conao3/lean-leanclove/stargazers"><img src="https://img.shields.io/github/stars/conao3/lean-leanclove?style=flat" alt="GitHub stars"></a>
</p>

<p align="center">
  <a href="#install">Install</a> |
  <a href="#functions-and-proofs">Functions and proofs</a> |
  <a href="#differences-from-clojure">Differences from Clojure</a> |
  <a href="#development">Development</a> |
  <a href="#license">License</a>
</p>

# leanclove

Lean 4 versions of selected `clojure.core` functions, with machine-checked laws.
leanclove works on ordinary Lean lists, options, and hash maps, and depends only on Lean's standard library.

The name pairs `lean` with `clove`, derived from Clojure.

```lean
import Leanclove

#eval Leanclove.splitWith (· < 3) [1, 2, 3, 1]  -- ([1, 2], [3, 1])
#eval Leanclove.partitionAll 2 [1, 2, 3, 4, 5]  -- [[1, 2], [3, 4], [5]]
#eval Leanclove.reductions (· + ·) 0 [1, 2, 3]  -- [0, 1, 3, 6]
#eval Leanclove.get (Leanclove.frequencies ["a", "b", "a"]) "a"  -- some 2

example (n : Nat) (xs : List Nat) :
    Leanclove.take n xs ++ Leanclove.drop n xs = xs :=
  Leanclove.take_append_drop n xs
```

## Install

Use Lean `leanprover/lean4:v4.35.0`. Add the following to your project's `lakefile.toml`:

```toml
[[require]]
name = "leanclove"
git = "https://github.com/conao3/lean-leanclove.git"
rev = "master"
```

Run `lake update leanclove`, then `import Leanclove` (or import individual modules `Leanclove.Seq`, `Leanclove.Map`, and `Leanclove.Function`). Pin `rev` to a commit for reproducible builds.

Prefer qualified calls such as `Leanclove.some`, `Leanclove.repeat`, and `Leanclove.partial`, or selective imports such as `open Leanclove (splitWith partitionAll frequencies)`. Opening the full `Leanclove` namespace introduces `Leanclove.some` alongside `Option.some`, while `repeat` and `partial` are reserved Lean keywords.

## Functions and proofs

| Area | Functions | Laws |
| --- | --- | --- |
| List access and construction | `first`, `rest`, `next`, `cons`, `conj`, `concat`, `last`, `butlast`, `nth` | Base and cons reductions, `butlast` and `last` reconstruction, concatenation associativity, and out-of-range indexing |
| Slices and chunks | `take`, `drop`, `takeWhile`, `dropWhile`, `splitAt`, `splitWith`, `partition`, `partitionAll`, `interleave`, `interpose` | Prefix/suffix reconstruction, split lengths and predicate boundaries, chunk counts and flatten laws, interleave and interpose reductions |
| Transformations and queries | `distinct`, `dedupe`, `mapcat`, `keep`, `mapIndexed`, `keepIndexed`, `reductions`, `some`, `every?`, `notAny?` | Membership, `Nodup`, and adjacent-distinctness laws, indexed lookup for `mapIndexed` and `reductions`, append and predicate equivalences |
| Finite generators | `iterate`, `repeat`, `range` | Exact lengths and element-by-index characterization |
| Maps and aggregations | `get`, `assoc`, `dissoc`, `update`, `merge`, `selectKeys`, `zipmap`, `groupBy`, `frequencies` | Same-key and cross-key lookup laws, stored-key preservation for `selectKeys`, group and frequency presence/absence and total count sum |
| Function helpers | `identity`, `constantly`, `comp`, `partial`, `complement`, `fnil`, `juxt` | Pointwise application, composition associativity and identity, double complement, `Option` fallback, and `juxt` indexing |

## Differences from Clojure

- **Modules and naming**: `Leanclove` re-exports `Leanclove.Seq`, `Leanclove.Map`, and `Leanclove.Function`. Clojure kebab-case names map to camelCase (`take-while` to `takeWhile`, `partition-all` to `partitionAll`, `select-keys` to `selectKeys`, `not-any?` to `notAny?`).
- **Eager, typed evaluation**: Functions operate eagerly on finite `List α`, `Option α`, and `Std.HashMap κ α` values, and predicates return `Bool`.
- **Absence and `Option` callbacks**: `first`, `next`, `last`, `nth`, and `get` return `Option` (`nth` and `get` take no default-value argument, and out-of-range `nth` returns `none`). `keep`, `keepIndexed`, and `some` accept `Option`-valued callbacks and keep `Option.some false` as a present result.
- **Fixed arities and list order**: `conj` prepends to lists. `assoc` and `dissoc` handle a single key, `concat`, `interleave`, and `merge` take two arguments (`merge` prefers the right map), and `update` passes the existing entry as `Option α`. `comp` composes two unary functions, `partial` fixes one argument of a binary function, and `juxt` accepts a homogeneous `List (α → β)`.
- **Counts, chunks, and pairing**: `take`, `drop`, `splitAt`, `partition`, `partitionAll`, `iterate`, `repeat`, and `range` take `Nat` counts. `splitAt n xs` returns `(xs, [])` when `n` exceeds `xs.length`, and `splitWith p xs` splits before the first element failing `p`. `partition` and `partitionAll` produce non-overlapping chunks without `step` or `pad` overloads and return `[]` for size `0` (`partition` drops a short trailing chunk; `partitionAll` keeps it). `interleave` and `zipmap` stop at the shorter list, with `zipmap` keeping the last value on duplicate keys. `range n` starts at `0`, `iterate n f seed` starts at `seed`, and `reductions` requires an explicit `init`.
- **Equality, hashing, and complexity**: `distinct` and `dedupe` require only `[BEq α]`; `distinct` delegates to `List.eraseDups` in O(n^2) time while keeping the first occurrence, whereas `dedupe`, `partitionAll`, `interleave`, and `iterate` execute tail-recursively at runtime via `@[csimp]`. On maps with non-structural `BEq`, `assoc` replaces an equivalent stored key while `selectKeys` preserves the original stored key (`getKey?_selectKeys` assumes `[EquivBEq κ] [LawfulHashable κ]`). Value-equality laws for `distinct`, `dedupe`, and map lookups assume `[LawfulBEq]`.

## Development

```sh
nix develop -c make check         # format-check, toolchain-check, build, lint, test, and audit
nix develop -c make build         # build library and test modules with warnings as errors
nix develop -c make lint          # run leankeel source checks
nix develop -c make test          # run Lean compile-time guard and theorem tests
nix develop -c make format-check  # check Nix formatting (treefmt) and whitespace (git diff --check)
nix build --no-link               # run sandboxed Nix package build and verification
```

`treefmt` formats `*.nix` files (`nix develop -c make format`). With Lean 4.35.0 on your `PATH`, you can also run `lake build --wfail` and `lake test` directly.

## License

[Apache License 2.0](LICENSE).
