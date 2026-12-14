#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
rev=a7472983dd51748e8c1a8669f1335991f7c5cd4b
if [[ ${1:-} != --check && ! -d .consumer/.git ]]; then
  git init -q .consumer
  git -C .consumer fetch --depth=1 "${1:-git@github.com:lialan/gisel-egraph-synth.git}" "$rev"
  git -C .consumer checkout --detach FETCH_HEAD
fi
[[ $(git -C .consumer rev-parse HEAD) == "$rev" ]]
[[ $(git -C .consumer ls-tree HEAD third_party/llvm-project | cut -f1 | cut -d' ' -f3) == 37a1706d0eac1774701a0a44d9fb4fa542f56fde ]]
# Reconstruct the expected tree without touching the consumer's own index.
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export GIT_INDEX_FILE="$tmp/index"
git -C .consumer read-tree "$rev"
for patch in "$PWD"/integration/*.patch; do
  [[ -f "$patch" ]] || continue
  git -C .consumer apply --cached "$patch"
  if [[ ${1:-} != --check ]] && ! git -C .consumer apply --reverse --check "$patch" 2>/dev/null; then
    git -C .consumer apply "$patch"
  fi
done
git -C .consumer diff --no-ext-diff --exit-code --stat
git -C .consumer ls-files --others --exclude-standard -- tools test lib include td > "$tmp/extra"
if [[ -s $tmp/extra ]]; then
  echo "Unexpected consumer sources" >&2
  cat "$tmp/extra" >&2
  exit 1
fi
