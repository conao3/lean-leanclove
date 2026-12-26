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

Lean 4 has no `split-with`, `partition-all`, `frequencies`, or `select-keys` under the names Clojure programmers know, so each project writes its own recursive version and then proves by hand that it loses no elements. leanclove provides these functions together with their proofs.

```sh
lake update leanclove  # after adding the [[require]] entry shown in Install
```

Before, with a handwritten function and proof:

```lean
def splitWith (p : Nat → Bool) : List Nat → List Nat × List Nat
  | [] => ([], [])
  | x :: xs =>
    if p x then
      let (before, after) := splitWith p xs
      (x :: before, after)
    else ([], x :: xs)

theorem splitWith_append (p : Nat → Bool) (xs : List Nat) :
    (splitWith p xs).1 ++ (splitWith p xs).2 = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [splitWith, h, ih]
```

After, with leanclove:

```lean
import Leanclove

#eval Leanclove.splitWith (fun x => x < 3) [1, 2, 3, 1]  -- ([1, 2], [3, 1])

example (p : Nat → Bool) (xs : List Nat) :
    (Leanclove.splitWith p xs).1 ++ (Leanclove.splitWith p xs).2 = xs := by simp
```

More examples:

```lean
#eval Leanclove.partitionAll 2 [1, 2, 3, 4, 5]  -- [[1, 2], [3, 4], [5]]
#eval Leanclove.reductions (fun acc x => acc + x) 0 [1, 2, 3]  -- [0, 1, 3, 6]
#eval Leanclove.get (Leanclove.frequencies ["a", "b", "a"]) "a"  -- some 2
```

leanclove works on ordinary Lean lists, options, and hash maps, and depends only on Lean's standard library.
The name pairs `lean` with `clove`, derived from Clojure.

## Install

Use Lean `leanprover/lean4:v4.35.0`. Add the following to your project's `lakefile.toml`:

```toml
[[require]]
name = "leanclove"
git = "https://github.com/conao3/lean-leanclove.git"
rev = "v0.1.0"
```

Run `lake update leanclove`, then `import Leanclove` (or import individual modules `Leanclove.Seq`, `Leanclove.Map`, `Leanclove.Function`, `Leanclove.Str`, `Leanclove.Set`, and `Leanclove.Transducer`).

Call functions qualified (`Leanclove.frequencies`), open selected names (`open Leanclove (splitWith partitionAll frequencies)`), or open the whole namespace. `Leanclove.some` is `protected`, so `some` still means `Option.some` after `open Leanclove`. `repeat` and `partial` are reserved Lean keywords. Always write `Leanclove.some`, `Leanclove.repeat`, and `Leanclove.partial` in full.

## Functions and proofs

| Area | Functions | Laws |
| --- | --- | --- |
| List access and construction | `first`, `rest`, `next`, `cons`, `conj`, `concat`, `last`, `butlast`, `nth` | Base and cons reductions, `butlast` and `last` reconstruction, concatenation associativity, and out-of-range indexing |
| Slices and chunks | `take`, `drop`, `takeWhile`, `dropWhile`, `splitAt`, `splitWith`, `partition`, `partitionAll`, `interleave`, `interpose` | Prefix/suffix reconstruction, split lengths and predicate boundaries, chunk counts and flatten laws, interleave and interpose reductions |
| Transformations and queries | `distinct`, `distinctHash`, `dedupe`, `mapcat`, `keep`, `mapIndexed`, `keepIndexed`, `reductions`, `some`, `every?`, `notAny?` | Membership, `Nodup`, and adjacent-distinctness laws, equality of `distinctHash` and `distinct`, indexed lookup for `mapIndexed` and `reductions`, append and predicate equivalences |
| Finite generators | `iterate`, `repeat`, `range` | Exact lengths and element-by-index characterization |
| Maps and aggregations | `get`, `assoc`, `dissoc`, `update`, `merge`, `selectKeys`, `zipmap`, `groupBy`, `frequencies` | Same-key and cross-key lookup laws, stored-key laws for `selectKeys` and `update`, equivalence of `update` with lookup then `assoc`, group and frequency presence/absence and total count sum |
| Function helpers | `identity`, `constantly`, `comp`, `partial`, `complement`, `fnil`, `juxt` | Pointwise application, composition associativity and identity, double complement, `Option` fallback, and `juxt` indexing |
| Strings (`Str`) | `trim`, `blank?`, `split`, `join`, `replace`, `upper`, `lower` | Whitespace classification, trimming blank strings, trailing field removal, intercalation and character mapping |
| Persistent sets (`Set`) | `conj`, `disj`, `union`, `intersection`, `difference`, `subset?` | Membership, inclusion transitivity, commutativity, associativity and reconstruction from difference and intersection |
| Transducers (`Transducer`) | `map`, `filter`, `take`, `dedupe`, `comp`, `transduce`, `into` | Equivalence to eager pipelines for arbitrary folds and list collection |

Transducers compose in input order. Each reduction has fresh state, stops when a stage reaches its limit, and avoids intermediate lists.

```lean
open Leanclove

#eval Str.split (Str.trim " a,,b, ") ","  -- ["a", "", "b"]
#eval Set.subset? (Std.HashSet.ofList [1]) (Std.HashSet.ofList [1, 2])  -- true
#eval Transducer.into [] (Transducer.comp Transducer.dedupe (Transducer.take 3))
  [1, 1, 2, 1, 3]  -- [1, 2, 1]
```

## Differences from Clojure

- **Modules and naming**: `Leanclove` re-exports `Leanclove.Seq`, `Leanclove.Map`, `Leanclove.Function`, `Leanclove.Str`, `Leanclove.Set`, and `Leanclove.Transducer`. Clojure kebab-case names map to camelCase (`take-while` to `takeWhile`, `partition-all` to `partitionAll`, `select-keys` to `selectKeys`, `not-any?` to `notAny?`).
- Strings use literal separators and patterns. Split discards trailing empty fields and preserves empty input as a single field. An empty separator splits into Unicode scalars. Case conversion is ASCII-only.
- Set operations use `Std.HashSet`. The algebraic laws compare sets by membership under lawful Boolean equality.
- Transducers consume finite lists. `into` appends outputs in order to its initial list. Predicates return `Bool`.
- **Absence and `Option` callbacks**: `first`, `next`, `last`, `nth`, and `get` return `Option` (`nth` and `get` take no default-value argument, and out-of-range `nth` returns `none`). `keep`, `keepIndexed`, and `some` accept `Option`-valued callbacks and keep `Option.some false` as a present result.
- **Fixed arities and list order**: `conj` prepends to lists. `assoc` and `dissoc` handle a single key, `concat`, `interleave`, and `merge` take two arguments (`merge` prefers the right map), and `update` passes the existing entry as `Option α`. `comp` composes two unary functions, `partial` fixes one argument of a binary function, and `juxt` accepts a homogeneous `List (α → β)`.
- **Counts, chunks, and pairing**: `take`, `drop`, `splitAt`, `partition`, `partitionAll`, `iterate`, `repeat`, and `range` take `Nat` counts. `splitAt n xs` returns `(xs, [])` when `n` exceeds `xs.length`, and `splitWith p xs` splits before the first element failing `p`. `partition` and `partitionAll` produce non-overlapping chunks without `step` or `pad` overloads and return `[]` for size `0` (`partition` drops a short trailing chunk; `partitionAll` keeps it). `interleave` and `zipmap` stop at the shorter list, with `zipmap` keeping the last value on duplicate keys. `range n` starts at `0`, `iterate n f seed` starts at `seed`, and `reductions` requires an explicit `init`.
- **Equality, hashing, and complexity**: `distinct` and `dedupe` require only `[BEq α]`. `distinct` keeps the first occurrence in O(n^2) time through `List.eraseDups`. With `[Hashable α]`, `distinctHash` returns the same list in expected O(n) time, like Clojure's `distinct`. `dedupe`, `partitionAll`, `interleave`, and `iterate` execute tail-recursively at runtime via `@[csimp]`. `update` looks its key up once. On maps with non-structural `BEq`, `assoc` and `update` replace an equivalent stored key while `selectKeys` preserves the original stored key. Map laws and `distinctHash_eq_distinct` assume `[EquivBEq]` and `[LawfulHashable]`, which hold for every key type with `[LawfulBEq]`. Membership laws for `distinct` and `dedupe` assume `[LawfulBEq]`.

## Development

```sh
nix develop -c make check         # format-check, toolchain-check, build, lint, test, and consumer-check
nix develop -c make build         # build library and test modules with warnings as errors
nix develop -c make lint          # run leankeel source checks
nix develop -c make test          # run Lean compile-time guard and theorem tests
nix develop -c make consumer-check  # build and run a separate package that requires leanclove
nix develop -c make audit         # run leanassay mutation checks on the theorems
nix develop -c make format-check  # check Nix formatting (treefmt) and whitespace (git diff --check)
nix build --no-link               # build the library package in the Nix sandbox
nix flake check                   # run the same verification as make check in the Nix sandbox
```

`make audit` builds the separate Lake package in `audit/`, which requires [leanassay](https://github.com/conao3/lean-leanassay) and checks that wrong versions of each function break its theorems. It downloads dependencies and is not part of `make check`, and `leanclove` itself has no dependencies.

CI runs `nix flake check`, `make check`, and `nix build --no-link` on x86_64 Linux, plus `make audit`, for pushes to `master` and pull requests. The same checks except `make audit` run on Apple silicon macOS weekly and on manual dispatch.

`treefmt` formats `*.nix` files (`nix develop -c make format`). With Lean 4.35.0 on your `PATH`, you can also run `lake build --wfail` and `lake test` directly.

## License

[Apache License 2.0](LICENSE).
