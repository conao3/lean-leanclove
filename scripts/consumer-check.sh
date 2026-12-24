#!/usr/bin/env bash
# Build and run a separate Lake package that requires leanclove from this checkout.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

cp "$root/lean-toolchain" "$work/"

cat >"$work/lakefile.toml" <<EOF
name = "consumer"
defaultTargets = ["consumer"]

[[require]]
name = "leanclove"
path = "$root"

[[lean_exe]]
name = "consumer"
root = "Main"
EOF

cat >"$work/Main.lean" <<'EOF'
import Leanclove
import Leanclove.Seq
import Leanclove.Map
import Leanclove.Function

open Leanclove (partitionAll frequencies)

example (n : Nat) (xs : List Nat) : Leanclove.take n xs ++ Leanclove.drop n xs = xs := by simp

def main : IO Unit := do
  unless partitionAll 2 [1, 2, 3] == [[1, 2], [3]] do
    throw <| IO.userError "unexpected partitionAll result"
  unless Leanclove.get (frequencies ["a", "b", "a"]) "a" == some 2 do
    throw <| IO.userError "unexpected frequencies result"
  IO.println "consumer: ok"
EOF

cd "$work"
lake --wfail build
lake exe consumer
