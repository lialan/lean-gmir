#!/bin/sh
# Check the wrapper in a private repository, including ignored outputs.
set -eu
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
repo="$tmp/test repo"
git init -q "$repo"
mkdir "$repo/mir-infra"
cp mir-infra/with-worktree.sh "$repo/mir-infra/"
cd "$repo"
git config user.name Tester
git config user.email tester@example.com
git config core.logAllRefUpdates true
printf '%s\n' '.build/' '.lake/' >.gitignore
echo original >source
git add .
git commit -qm initial
git worktree add -q --detach "$tmp/sibling"
echo modified >source

run() {
  printf 'pwd >"$1/tree"\n%s\n' "$1" | sh mir-infra/with-worktree.sh sh -es -- "$tmp"
}
run '
  test "$(cat source)" = original
  mkdir -p .lake/build/bin .build/mir
  touch .lake/build/bin/gmir .build/mir/mir-llc
  ln -s "$1/sibling" .build/llvm
  echo passed >"$1/result"
'
test ! -e "$(cat "$tmp/tree")"
test "$(cat "$tmp/result")" = passed
test "$(cat source)" = modified
test "$(cat "$tmp/sibling/source")" = original

if run 'exit 17'; then exit 1; else test "$?" = 17; fi
test -d "$(cat "$tmp/tree")"
run 'echo edited >source'
test "$(cat "$(cat "$tmp/tree")/source")" = edited
run 'mkdir -p .build/run && touch .build/run/report.json'
test -f "$(cat "$tmp/tree")/.build/run/report.json"
run 'touch result'
test -f "$(cat "$tmp/tree")/result"
run 'mkdir -p .build/llvm && touch .build/llvm/source-pin'
test -f "$(cat "$tmp/tree")/.build/llvm/source-pin"
run 'git commit -qm keep --allow-empty && git reset -q --soft HEAD^'
test -d "$(cat "$tmp/tree")"
