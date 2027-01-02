#!/bin/sh
# Use the real public dispatcher. Neither old Python nor Lean tools are on PATH.
set -eu
cd "$(dirname "$0")/../.."
root=$PWD
. ./mir-infra/tests/runtime.sh
bin=$(cd "${MIR_BUILD:-.build/mir}" && pwd)
mkdir "$1"
cd "$1"
mkdir -p .lake/build/bin .build/mir
stage_tool "$root/.lake/build/bin/gmir" .lake/build/bin
unset GMIR_MIR_ENGINE PYTHONPATH
gm=.lake/build/bin/gmir
fixture=$root/tests/gmir/legalize-i8.ll
if PATH=/missing "$gm" pass "$fixture" --pass legalizer --diff-only >missing.out 2>missing.err; then exit 1; fi
grep -q 'build the LLVM backend' missing.err
for tool in mir-llc mir mir-check gmir-native; do
  stage_tool "$bin/$tool" .build/mir
done
for engine in paired invalid; do
  for command in verify pass replay; do
    if GMIR_MIR_ENGINE=$engine PATH=/missing "$gm" "$command" --help >out 2>err; then exit 1; fi
    grep -q 'GMIR_MIR_ENGINE must be native or unset' err
  done
done
GMIR_MIR_ENGINE=native PATH=/missing "$gm" verify --help >out
PATH=/missing "$gm" analyze "$root/examples/value-tracking.mir" --llc=.build/mir/mir-llc \
  --mtriple aarch64 --rewrite "$root/examples/ctlz-nonzero.mir" >annotated
grep -q '^pre %5 KnownBits:.*IsKnownNeverZero:1' annotated
PATH=/missing .build/mir/mir-llc -mtriple=aarch64 \
  '-passes=print<gisel-value-tracking>,print<gisel-value-tracking-fpclass>' \
  "$root/examples/value-tracking.mir" -o canonical.mir 2>facts
PATH=/missing "$gm" analyze canonical.mir facts --mtriple=aarch64 \
  --rewrite "$root/examples/ctlz-nonzero.mir" >imported
cmp annotated imported
PATH=/missing "$gm" analyze canonical.mir facts \
  --rewrite "$root/examples/ctlz-nonzero.mir" >saved
cmp annotated saved
PATH=/missing "$gm" analyze facts --rewrite "$root/examples/ctlz-nonzero.mir" >unbound
cmp annotated unbound
PATH=/missing "$gm" analyze "$root/examples/value-tracking.mir" >indexed
grep -q '"assertion":"align(%7, 8)"' indexed
PATH=/missing "$gm" pass "$fixture" --pass legalizer --diff-only --output evidence >result
grep -q '"engine":"llvm-cpp"' result
grep -q '"GMIR_CHANGE":2' result
PATH=/missing "$gm" pass "$fixture" --pass legalizer --file-diff --diff-only --output stops >delta
grep -q '"GMIR_CHANGE":2' delta
grep -q '"byteExact":true' delta
checks=$root/mir-infra/tests/expectation.mir
if PATH=/missing "$gm" verify --mir-checks "$checks" --diff-only >out 2>err; then exit 1; fi
grep -q FileCheck err
mkdir -p .build/llvm/out/bin
stage_tool "$root"/.build/llvm/out/bin/FileCheck .build/llvm/out/bin
PATH=/missing "$gm" verify --mir-checks "$checks" --diff-only --output expectation >result
grep -q '"fileCheck":"passed"' result
mv .build/mir/mir disabled-search
PATH=/missing "$gm" replay --strict --evidence expectation >checked
grep -q '"status":"ACCEPTED"' checked
mv .build/llvm/out/bin/FileCheck disabled-filecheck
if PATH=/missing "$gm" replay --strict --evidence expectation >out 2>err; then exit 1; fi
grep -q FileCheck err
PATH=/missing "$gm" replay --strict --evidence stops >reconstructed
grep -q '"status":"ACCEPTED"' reconstructed
grep -q '"libraryChecks":0' reconstructed
PATH=/missing "$gm" replay --strict --evidence evidence >checked
grep -q '"status":"ACCEPTED"' checked
PATH="$PWD/.build/mir" gmir-native replay --strict --evidence evidence >direct
cmp checked direct
if PATH=/missing "$gm" pass "$fixture" --pass legalizer --diff-only >search.out 2>search.err; then exit 1; fi
grep -Eq 'executable not found|subprocess failed: .*No such file or directory' search.err
echo 'Public dispatch, missing backend, missing search and isolated structural replay passed'
remove_tools
