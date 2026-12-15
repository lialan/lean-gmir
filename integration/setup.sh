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
# Later patches can edit lines introduced by earlier ones. Match the entire
# checkout to a known prefix before applying the remaining changes together.
prefix=
for patch in "$PWD"/integration/*.patch; do
  [[ -f "$patch" ]] || continue
  if [[ ${1:-} != --check ]] && git -C .consumer diff --no-ext-diff --quiet &&
     [[ -z $(git -C .consumer ls-files --others --exclude-standard -- tools test lib include td) ]]; then
    prefix=$(git -C .consumer write-tree)
  fi
  git -C .consumer apply --cached "$patch"
done
if [[ -n $prefix ]] && ! git -C .consumer diff --cached --quiet "$prefix"; then
  git -C .consumer diff --cached --no-ext-diff --binary "$prefix" | git -C .consumer apply
fi
git -C .consumer diff --no-ext-diff --exit-code --stat
git -C .consumer ls-files --others --exclude-standard -- tools test lib include td > "$tmp/extra"
if [[ -s $tmp/extra ]]; then
  echo "Unexpected consumer sources" >&2
  cat "$tmp/extra" >&2
  exit 1
fi
