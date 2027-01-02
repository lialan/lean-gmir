#!/bin/sh
# Run a foreground job at HEAD. Put results outside the temporary checkout.
# Only .lake/build, .build/mir and the LLVM symlink are disposable.
set -eu
if [ "$#" -eq 0 ]; then
  echo "usage: $0 COMMAND [ARG ...]" >&2
  exit 2
fi
cd "$(dirname "$0")/.."
mkdir -p .build
tree=$(mktemp -d "$PWD/.build/worktree.XXXXXXXX")
git worktree add -q --detach "$tree" HEAD
trap 'echo "Retained worktree $tree" >&2' EXIT

# Keep detached commits even if the job resets HEAD before it finishes.
identity() {
  git -C "$tree" rev-parse --absolute-git-dir HEAD --symbolic-full-name HEAD &&
    git -C "$tree" reflog show --format=%H HEAD
}
before=$(identity)
(
  cd "$tree"
  export PYTHONDONTWRITEBYTECODE=1
  "$@"
)
after=$(identity)
[ "$before" = "$after" ] || exit 0

# Git permits removal of ignored files. Keep ignored evidence and caches too.
set -- . ':(exclude).lake/build' ':(exclude).build/mir'
if [ -L "$tree/.build/llvm" ]; then
  set -- "$@" ':(exclude).build/llvm'
fi
changes=$(git -C "$tree" status --porcelain --ignored --untracked-files=all -- "$@")
[ -z "$changes" ] || exit 0
git worktree remove "$tree"
trap - EXIT
