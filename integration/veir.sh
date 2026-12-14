#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
v=.build/veir
rev=4492d36265d138854865563537e1a15a1efe94dd
if [[ ! -d $v/.git ]]; then
  git init -q "$v"
  git -C "$v" fetch --depth=1 https://github.com/opencompl/veir.git "$rev"
  git -C "$v" checkout --detach FETCH_HEAD
fi
[[ $(git -C "$v" rev-parse HEAD) == "$rev" ]]
cmp lean-toolchain "$v/lean-toolchain"
lake build GMIR.Scalar
(cd "$v" && lake build Veir.Data.LLVM.Int.Bitblast)
LEAN_PATH=".lake/build/lib/lean:$v/.lake/build/lib/lean" lean tests/Veir.lean
