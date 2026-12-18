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
[[ -z $(git -C "$v" status --porcelain) ]]
[[ $(lean --githash) == 8ace68f13a4e75a6379035dc8cb6366221ca8c1d ]]
# The pinned VeIR tree predates the release. Run Lake from the GMIR root
# so both sides of the bridge use GMIR's compiler, leaving VeIR untouched.
[[ $(lake -d "$v" env lean --githash) == "$(lean --githash)" ]]
lake build GMIR.Scalar
lake -d "$v" build Veir.Data.LLVM.Int.Bitblast
coinductive="$v/.lake/packages/Coinductive"
[[ $(git -C "$coinductive" rev-parse HEAD) == a63e4d1905b50da0523e131842fae3fa12027e58 ]]
[[ -z $(git -C "$coinductive" status --porcelain) ]]

export LEAN_PATH=".lake/build/lib/lean:$v/.lake/build/lib/lean"
lean --run tests/Imports.lean GMIR.Scalar | LC_ALL=C sort > .build/core.modules
lean --run tests/Imports.lean GMIR.Scalar Veir.Data.LLVM.Int.Bitblast | LC_ALL=C sort > .build/veir.modules
sha256sum --check <<'SUMS'
9a3b40c90bdbf14757c9a42818ea4878523133a630c86bda71ce8fc21fd0b8dc  .build/core.modules
a4d9b7a360c0697c29658a0be8ee4e241bd5c8665c1e7b781be2ba7e18f91a7a  .build/veir.modules
SUMS
lean tests/Veir.lean
