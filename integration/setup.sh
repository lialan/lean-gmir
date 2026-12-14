#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
rev=a7472983dd51748e8c1a8669f1335991f7c5cd4b
if [[ ! -d .consumer/.git ]]; then
  git init -q .consumer
  git -C .consumer fetch --depth=1 "${1:-git@github.com:lialan/gisel-egraph-synth.git}" "$rev"
  git -C .consumer checkout --detach FETCH_HEAD
fi
[[ $(git -C .consumer rev-parse HEAD) == "$rev" ]]
[[ $(git -C .consumer ls-tree HEAD third_party/llvm-project | cut -f1 | cut -d' ' -f3) == 37a1706d0eac1774701a0a44d9fb4fa542f56fde ]]
for patch in "$PWD"/integration/*.patch; do
  [[ -f "$patch" ]] || continue
  if ! git -C .consumer apply --reverse --check "$patch" 2>/dev/null; then
    git -C .consumer apply "$patch"
  fi
done
