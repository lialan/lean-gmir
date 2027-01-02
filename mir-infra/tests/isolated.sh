#!/bin/sh
# Build a runtime tree with the public executable, models and *only* the
# process bridge. No analysis Python, search on replay, or installed package.
set -eu
cd "$(dirname "$0")/../.."
root=$PWD
. ./mir-infra/tests/runtime.sh
target=${1:?fresh test directory, or --list}
shift
# Use the same suite list and the same checks for focused and full runs.
suites="chain review translation file-diff import-defaults store-address store-choice value-types freeze frame-freeze thread-pointer select-freeze undefined-value shared-pick shuffle bitcast fields ptrmask
ptr-add debug-value aarch64-store aarch64-outputs aarch64-elements aarch64-icmp aarch64-conditions aarch64-select aarch64-extrema aarch64-unmerge aarch64-banks orc value-opcodes wide-load scalable-insert insert-return bit-ops widen-min widen-sat merge-sign split-select fold-select trunc-shift float-import float-half float-legalize float-compare float-predicates float-arith float-flags float-subtract float-negate float-round float-fused float-extrema float-modes float-conversion-modes float-joined float-extend float-pack float-padding float-vector float-words float-sign float-division integer-lowering canonicalize opaque fast-math time-limit premises dumps scalable amdgpu-opcodes amdgpu-intrinsics derived atomics ldexp med3 regbank regbank-memory bank-rule vcc scalar-carry scalar-bfe choice-flag wave-copy
ir-facts frexp build-vector store-context split-access object-bytes one-sided-store uniform-register unread-flags rewrite rewrite-batch rewrite-witness rewrite-reasons wordsym policies interleave
register-bytes neon-transfer neon-shuffle neon-splat vector-lanes pointer-spaces pointer-values expectation expectation-blocks branch integer-blocks pull-request interface rewrite-functions entry-contract parallel tool-error replay-question stop-children lean-bridge run-cache"
# A measurement runs only by its name and is not in the list.
measurements="rewrite-paths"
if [ "$target" = --list ]; then
  printf '%s\n' $suites
  exit 0
fi
if [ "$#" -eq 0 ]; then
  set -- $suites
fi
for name do
  found=false
  for suite in $suites $measurements; do
    if [ "$suite" = "$name" ]; then
      found=true
      break
    fi
  done
  if ! "$found"; then
    echo "unknown isolated suite '$name', choose from $suites" >&2
    exit 2
  fi
done
mkdir "$target"
target=$(cd "$target" && pwd)
mkdir -p "$target"/.lake/build/bin "$target"/.build/mir \
         "$target"/tests "$target"/region-core
mkdir -p "$target"/.build/llvm/out/bin
mkdir "$target"/mir-infra
cp mir-infra/build-pr.sh mir-infra/lean_bridge.py "$target"/mir-infra/
stage_tool .build/llvm/out/bin/FileCheck "$target"/.build/llvm/out/bin/
cp lean-toolchain lakefile.toml lake-manifest.json GMIR.lean AMDGCN.lean "$target/"
cp -R GMIR "$target/"
cp -R region-core/lean "$target/region-core/"
cp tests/Trust.lean "$target/tests/"
ln -s "$root/.lake/build/lib" "$target/.lake/build/lib"
stage_tool .lake/build/bin/gmir "$target/.lake/build/bin/"
# CI installs a leanchecker that checks each library content one time.
if [ -x .lake/build/bin/leanchecker ]; then
  cp .lake/build/bin/leanchecker "$target/.lake/build/bin/"
fi
for exe in mir mir-check gmir-native mir-llc; do
  stage_tool "${MIR_BUILD:-.build/mir}/$exe" "$target/.build/mir/"
done
cd "$target"
unset GMIR_MIR_ENGINE PYTHONPATH GMIR_TEST_LIBRARY_CACHE GMIR_TEST_LIBRARY_CACHE_REPLAY
# The suites count the library checks of each command. The suite time-limit tests the store with its own directory.
export GMIR_LIBRARY_STORE=0
test ! -e region-core/python
test ! -e integration/cli.py
gmir=$target/.lake/build/bin/gmir
prove_chain() {
  fixture=$root/tests/gmir/fixtures/24.0.0git/chain-n100
  "$gmir" diff "$fixture/before.mir" "$fixture/after.mir" --strict-ci --output evidence >report
  grep -q '"PROVED":1' report
  grep -q '"basis":"two-function-theorems"' report
  grep -q '"prefix":102' evidence/binding-0.json
  grep -q 'theorem programVerified' evidence/reverse-0.lean
  python3 -I -S "$root/mir-infra/tests/replay-claims.py" evidence
}
replay_chain() {
  "$gmir" replay --strict --evidence evidence >replayed
  grep -q '"status":"ACCEPTED"' replayed
  mv evidence/request.json request
  if "$gmir" replay --strict --evidence evidence >lost.out 2>lost.err; then exit 1; fi
  grep -q 'cannot open .*request.json' lost.err
  mv request evidence/request.json
  mv evidence/claim-0.lean original
  printf 'theorem forged : False := by sorry\n' >evidence/claim-0.lean
  if "$gmir" replay --strict --evidence evidence >bad.out 2>bad.err; then exit 1; fi
  grep -q 'claim rejected' bad.err
  mv original evidence/claim-0.lean
  echo 'Native bidirectional long-chain proof and strict replay passed in isolation'
}

for phase in prove replay; do
  if [ "$phase" = replay ]; then
    mv .build/mir/mir disabled-search
  fi
  for name do
    case "$name" in
      chain) "${phase}_chain" ;;
      expectation) sh "$root/mir-infra/tests/expectation.sh" "$phase" ;;
      pull-request)
        # This suite runs both phases in one offline Git fixture.
        if [ "$phase" = prove ]; then
          sh "$root/mir-infra/tests/pull-request.sh" "$target/pr"
        fi
        ;;
      rewrite-paths)
        if [ "$phase" = prove ]; then
          python3 -I -S "$root/mir-infra/tests/rewrite-paths.py" --equiv
        fi
        ;;
      *) python3 -I -S "$root/mir-infra/tests/$name.py" "$phase" ;;
    esac
  done
done
remove_tools
rm -f .lake/build/lib lean-toolchain lakefile.toml lake-manifest.json GMIR.lean AMDGCN.lean \
  tests/Trust.lean mir-infra/build-pr.sh mir-infra/lean_bridge.py
rm -r GMIR region-core/lean
