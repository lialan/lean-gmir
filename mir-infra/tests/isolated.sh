#!/bin/sh
# Build a runtime tree with the public executable, models and *only* the
# process bridge. No analysis Python, search on replay, or installed package.
set -eu
cd "$(dirname "$0")/../.."
root=$PWD
target=${1:?fresh test directory}
mkdir "$target"
target=$(cd "$target" && pwd)
mkdir -p "$target"/.lake/build/bin "$target"/.build/mir "$target"/integration \
         "$target"/tests "$target"/region-core
mkdir -p "$target"/.build/llvm/out/bin
mkdir "$target"/mir-infra
cp mir-infra/build-pr.sh "$target"/mir-infra/
cp .build/llvm/out/bin/FileCheck "$target"/.build/llvm/out/bin/
cp lean-toolchain lakefile.toml lake-manifest.json GMIR.lean AMDGCN.lean "$target/"
cp -R GMIR "$target/"
cp -R region-core/lean "$target/region-core/"
cp tests/Trust.lean "$target/tests/"
cp integration/lean_bridge.py "$target/integration/"
ln -s "$root/.lake/build/lib" "$target/.lake/build/lib"
cp .lake/build/bin/gmir "$target/.lake/build/bin/"
for exe in mir mir-check gmir-native mir-llc; do
  cp .build/mir/"$exe" "$target/.build/mir/"
done
cd "$target"
unset GMIR_MIR_ENGINE PYTHONPATH GMIR_TEST_LIBRARY_CACHE GMIR_TEST_LIBRARY_CACHE_REPLAY
test ! -e region-core/python
test ! -e integration/cli.py
gmir=$target/.lake/build/bin/gmir
fixture=$root/tests/gmir/fixtures/24.0.0git/chain-n100
"$gmir" diff "$fixture/before.mir" "$fixture/after.mir" --strict-ci --output evidence >report
grep -q '"PROVED":1' report
grep -q '"basis":"two-function-theorems"' report
grep -q '"prefix":102' evidence/binding-0.json
grep -q 'theorem programVerified' evidence/reverse-0.lean
python3 -I -S "$root/mir-infra/tests/replay-claims.py" evidence
python3 -I -S "$root/mir-infra/tests/review.py" prove
python3 -I -S "$root/mir-infra/tests/translation.py" prove
python3 -I -S "$root/mir-infra/tests/file-diff.py" prove
python3 -I -S "$root/mir-infra/tests/store-choice.py" prove
python3 -I -S "$root/mir-infra/tests/shuffle.py" prove
python3 -I -S "$root/mir-infra/tests/bitcast.py" prove
python3 -I -S "$root/mir-infra/tests/ptrmask.py" prove
python3 -I -S "$root/mir-infra/tests/ptr-add.py" prove
python3 -I -S "$root/mir-infra/tests/orc.py" prove
python3 -I -S "$root/mir-infra/tests/scalable-insert.py" prove
python3 -I -S "$root/mir-infra/tests/insert-return.py" prove
python3 -I -S "$root/mir-infra/tests/bit-ops.py" prove
python3 -I -S "$root/mir-infra/tests/trunc-shift.py" prove
python3 -I -S "$root/mir-infra/tests/ldexp.py" prove
python3 -I -S "$root/mir-infra/tests/med3.py" prove
python3 -I -S "$root/mir-infra/tests/regbank.py" prove
python3 -I -S "$root/mir-infra/tests/frexp.py" prove
python3 -I -S "$root/mir-infra/tests/build-vector.py" prove
python3 -I -S "$root/mir-infra/tests/store-context.py" prove
python3 -I -S "$root/mir-infra/tests/rewrite.py" prove
python3 -I -S "$root/mir-infra/tests/rewrite-batch.py" prove
python3 -I -S "$root/mir-infra/tests/policies.py" prove
python3 -I -S "$root/mir-infra/tests/interleave.py" prove
python3 -I -S "$root/mir-infra/tests/register-bytes.py" prove
python3 -I -S "$root/mir-infra/tests/neon-transfer.py" prove
sh "$root/mir-infra/tests/expectation.sh" prove
sh "$root/mir-infra/tests/pull-request.sh" "$target/pr"
mv .build/mir/mir disabled-search
python3 -I -S "$root/mir-infra/tests/review.py" replay
python3 -I -S "$root/mir-infra/tests/translation.py" replay
python3 -I -S "$root/mir-infra/tests/file-diff.py" replay
python3 -I -S "$root/mir-infra/tests/store-choice.py" replay
python3 -I -S "$root/mir-infra/tests/shuffle.py" replay
python3 -I -S "$root/mir-infra/tests/bitcast.py" replay
python3 -I -S "$root/mir-infra/tests/ptrmask.py" replay
python3 -I -S "$root/mir-infra/tests/ptr-add.py" replay
python3 -I -S "$root/mir-infra/tests/orc.py" replay
python3 -I -S "$root/mir-infra/tests/scalable-insert.py" replay
python3 -I -S "$root/mir-infra/tests/insert-return.py" replay
python3 -I -S "$root/mir-infra/tests/bit-ops.py" replay
python3 -I -S "$root/mir-infra/tests/trunc-shift.py" replay
python3 -I -S "$root/mir-infra/tests/ldexp.py" replay
python3 -I -S "$root/mir-infra/tests/med3.py" replay
python3 -I -S "$root/mir-infra/tests/regbank.py" replay
python3 -I -S "$root/mir-infra/tests/frexp.py" replay
python3 -I -S "$root/mir-infra/tests/build-vector.py" replay
python3 -I -S "$root/mir-infra/tests/store-context.py" replay
python3 -I -S "$root/mir-infra/tests/rewrite.py" replay
python3 -I -S "$root/mir-infra/tests/rewrite-batch.py" replay
python3 -I -S "$root/mir-infra/tests/policies.py" replay
python3 -I -S "$root/mir-infra/tests/interleave.py" replay
python3 -I -S "$root/mir-infra/tests/register-bytes.py" replay
python3 -I -S "$root/mir-infra/tests/neon-transfer.py" replay
sh "$root/mir-infra/tests/expectation.sh" replay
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
