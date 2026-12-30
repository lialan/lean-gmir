#!/bin/sh
# Exercise retrieval using synthetic Git objects and a local API fixture.
# The real Git index, FileCheck, MIR importer and proof bridge run unchanged.
set -eu
root=$(cd "$(dirname "$0")" && pwd)
gm=$PWD/.lake/build/bin/gmir
llc=$PWD/.build/mir/mir-llc
mkdir "$1"
cd "$1"
unset GMIR_MIR_ENGINE
export GMIR_CACHE=$PWD/cache
export PATH="$PWD:$PATH"
mkdir repo
git init -q repo
git -C repo config user.name Test
git -C repo config user.email test@example.invalid
path=llvm/test/CodeGen/AMDGPU
mkdir -p "repo/$path"
echo original >repo/implementation.cpp
commit() {
  git -C repo add .
  git -C repo commit -qm "$1"
  git -C repo rev-parse HEAD
}
base=$(commit base)
echo changed >repo/implementation.cpp
sed 's/exchange_inputs/renamed/g; s/regbankselect/reg-bank-select/; /CHECK-NEXT/s/G_ADD/G_SUB/' "$root/expectation.mir" >"repo/$path/change.mir"
sed -i '1s/ -run-pass/ \\\n# RUN: -run-pass/' "repo/$path/change.mir"
# Preserve valid sibling pipelines when another RUN is unsupported.
sed -n '1s/regbankselect/reg-bank-select/; 1s/ -run-pass/ -passes/p; 1s/FileCheck %s/FileCheck %s --unknown/p' "$root/expectation.mir" >>"repo/$path/change.mir"
head=$(commit head)
git -C repo checkout -q --detach "$base"
echo unrelated >repo/separate
main=$(commit main)
export base head main
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0="url.file://$PWD/repo.insteadOf"
export GIT_CONFIG_VALUE_0=https://github.com/llvm/llvm-project.git
cat >gh <<'API'
#!/bin/sh
set -eu
case "$2" in
  */commits/main)
    echo main >>"$GMIR_CACHE.requests"
    echo "{\"sha\":\"$main\"}" ;;
  */compare/*) echo "{\"merge_base_commit\":{\"sha\":\"$base\"}}" ;;
  */pulls/*/files*)
    printf '[[{"filename":"implementation.cpp","status":"modified"},{"filename":"llvm/test/CodeGen/AMDGPU/change.%s","status":"added"}]]\n' "${ext:-mir}" ;;
  */pulls/*)
    echo "{\"head\":{\"sha\":\"$head\"},\"base\":{\"sha\":\"$base\"},\"changed_files\":${count:-2}}" ;;
  *) exit 1 ;;
esac
API
chmod +x gh
# Provide revision-tagged test compilers without building a synthetic LLVM tree.
# Only the sandbox launcher is replaced. Both pipelines still run real llc.
cat >bwrap <<'LAUNCH'
#!/bin/sh
set -eu
while test "$1" != "--"; do compiler=${binary:-}; binary=$1; shift; done
shift 2
exec "$compiler" "$@"
LAUNCH
chmod +x bwrap
cache_compilers() {
  tree=$(
    export GIT_INDEX_FILE="$PWD/test-index"
    git -C repo read-tree "$main"
    git -C repo diff "$base" "$head" | git -C repo apply --cached
    git -C repo write-tree
  )
  for rev in "$main" "$tree"; do
    dir="$GMIR_CACHE/native-tools/$rev/AMDGPU"
    mkdir -p "$dir"
    cat >"$dir/llc" <<EOF
#!/bin/sh
if test "\$1" = --version; then
  echo "LLVM version 24.0.0-gmir-$rev"
  exit 0
fi
exec "$llc" "\$@"
EOF
    chmod +x "$dir/llc"
  done
}
cache_compilers
# Pass checks the submitted input with one compiler, ignoring FileCheck
# expectations. Exercise both pass managers and a conflicting IR boundary.
(
  "$gm" pass 42 --diff-only --output pass-mir >captured
  grep -q '"format":"NativePass/v1"' captured
  grep -q "\"testRevision\":\"$head\"" captured
  grep -q '"GMIR_CHANGE":3' captured
  grep -q '"unsupportedTests":0' captured
  git -C repo checkout -q --detach "$head"
  mv "repo/$path/change.mir" "repo/$path/change.ll"
  cat >"repo/$path/change.ll" <<'IR'
; RUN: llc -global-isel -stop-before=legalizer <%s
; RUN: llc -global-isel -stop-after=instruction-select %s
; RUN: llc -global-isel %s %s
target triple = "amdgcn-amd-amdhsa"
define i32 @narrow(i32 %x) {
  %lo = trunc i32 %x to i8
  %v = zext i8 %lo to i32
  ret i32 %v
}
IR
  head=$(commit ir)
  export ext=ll
  git -C repo checkout -q --detach "$main"
  "$gm" pass 43 --pass legalizer --diff-only --output pass-ir >captured
  grep -q '"GMIR_CHANGE":1' captured
  grep -q '"UNSUPPORTED":2' captured
  grep -q 'RUN boundary conflicts' captured
  grep -q 'expected a single llc input' captured
  "$gm" pass 43 --run 'llc -global-isel %s' --pass legalizer --diff-only --output override >captured
  grep -q '"unsupportedTests":0' captured
  grep -q '"GMIR_CHANGE":1' captured
  git -C repo checkout -q --detach "$head"
  # Compile literal substitutions as data. Reject regexes and command flags.
  cat >"repo/$path/change.ll" <<'IR'
; RUN: sed 's/Word/i32/g' %s | llc -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1100 -global-isel -stop-after=legalizer
; RUN: sed 's/W.rd/i32/g' %s | llc -mtriple=amdgcn-amd-amdhsa -global-isel
; RUN: sed 's/Word/i32/e' %s | llc -mtriple=amdgcn-amd-amdhsa -global-isel
define Word @identity(Word %x) { ret Word %x }
IR
  head=$(commit literal)
  cache_compilers
  # A shorter second trace must not inherit a completed function from main.
  cp "$GMIR_CACHE/native-tools/$main/AMDGPU/llc" unpadded-llc
  sed -i '/^exec /i printf "%4096s\\n" "" >&2' "$GMIR_CACHE/native-tools/$main/AMDGPU/llc"
  git -C repo checkout -q --detach "$main"
  "$gm" verify --pr 47 --diff-only --output literal >captured
  grep -q '"NO_GMIR_CHANGE":1' captured
  grep -q '"unsupportedTests":2' captured
  grep -q 'unsupported literal substitution' captured
  grep -q 'define i32 @identity(i32' literal/run-0/input.mir
  "$gm" replay --strict --evidence literal >accepted
  mv unpadded-llc "$GMIR_CACHE/native-tools/$main/AMDGPU/llc"
  grep -q '"status":"ACCEPTED"' accepted
)
rc=0
"$gm" verify --pr 42 --output evidence --strict-ci >result || rc=$?
test "$rc" = 4
grep -q '"REFUTED":2' result
python3 -I -S - <<'CHECK'
import json
with open("result") as source:
    report = json.load(source)
assert report["summary"]["verdict"] == "EXPECTATION_REFUTED"
assert report["summary"]["expectationRefutations"] == 2
counts = report["countsByComparison"]
assert counts["patched_refines_main"] == {"NO_GMIR_CHANGE": 3}
assert counts["expected_mir_refines_input"] == {"REFUTED": 2}
CHECK
grep -q '"NO_GMIR_CHANGE":3' result
grep -q '"UNSUPPORTED":1' result
grep -q '"unsupportedTests":1' result
grep -q 'unsupported FileCheck pipeline' result
grep -q '"renamed":' result
grep -q '"comparison":"expected_mir_refines_input"' result
grep -q '"scope":"Function"' result
grep -Fq '"witness":[[1,0],[[1,4294967295]]]' result
grep -q "\"main\":\"$main\"" result
grep -q '"path":"implementation.cpp"' result
grep -q '"hunks":\["@@ -0,0 +1,' result
reject() {
  reason=$1
  shift
  if "$gm" "$@" >out 2>err; then exit 1; fi
  grep -Fq -- "$reason" err
}
reject '--equiv requires' verify --pr 42 --equiv --diff-only
reject '--equiv requires' verify --pr 42 --equiv --forward
reject 'expected a positive LLVM PR number' verify --pr 42 043
reject 'without a fixed compiler pair' verify --pr 42 43 --base-llc "$llc" --head-llc "$llc"
# A duplicate must neither fetch main twice nor duplicate any obligations.
: >"$GMIR_CACHE.requests"
rc=0
"$gm" verify --pr 43 42 43 --diff-only --strict-ci --output batch >combined || rc=$?
test "$rc" = 3
test "$(cat "$GMIR_CACHE.requests")" = main
grep -Fq '"prs":[43,42]' batch/request.json
grep -q '"GMIR_CHANGE":4' combined
grep -q '"UNSUPPORTED":2' combined
# Refutations must take precedence over unsupported pipelines in the parent.
rc=0
"$gm" verify --pr 43 42 --strict-ci --output proofs >proved || rc=$?
test "$rc" = 4
grep -q '"REFUTED":4' proved
python3 -c 'import json, sys; summary = json.load(sys.stdin)["summary"]; assert summary["verdict"] == "EXPECTATION_REFUTED"; assert summary["expectationRefutations"] == 4' <proved
grep -q '"libraryChecks":2' proved
# Removing nuw admits an additional defined result on overflow. Only the
# reverse direction has a counterexample.
(
  git -C repo checkout -q --detach "$head"
  sed 's/regbankselect/reg-bank-select/; s/= G_ADD %0/= nuw G_ADD %0/' "$root/expectation.mir" >"repo/$path/change.mir"
  head=$(commit overflow)
  cache_compilers
  git -C repo checkout -q --detach "$main"
  rc=0
  "$gm" verify --pr 45 --equiv --strict-ci --output equiv >both || rc=$?
  test "$rc" = 4
  grep -q '"REFUTED":1' both
  grep -q '"forwardStatus":"PROVED"' both
  grep -q '"direction":"both"' both
  grep -q '"direction":"old_refines_new"' both
  grep -Fq '"witness":[[4294967295,4294967295],[[4294967294,null]]]' both
  grep -q '"equivalence":true' equiv/request.json
)
# An unsupported expectation must not hide a later independent proof.
(
  git -C repo checkout -q --detach "$head"
  # SHORT passes FileCheck but omits the return. CHECK is complete.
  sed '1s/regbankselect/reg-bank-select/
       1{h; s/$/ --check-prefix=ABSENT/; p; g; s/$/ --check-prefix=SHORT/; p; g;}
       /; CHECK/{/S_ENDPGM/!{h; s/; CHECK/; SHORT/; p; g;}}' \
    "$root/expectation.mir" >"repo/$path/change.mir"
  head=$(commit mixed)
  cache_compilers
  git -C repo checkout -q --detach "$main"
  "$gm" verify --pr 46 --output mixed >mixed-result
  grep -q '"PROVED":1' mixed-result
  grep -q '"UNSUPPORTED":2' mixed-result
  grep -q 'MIR_EXPECTATION' mixed/run-1/unsupported.json
  grep -q 'explicit return' mixed/run-3/unsupported.json
  grep -q '"PROVED":1' mixed/run-5/report.json
  "$gm" replay --strict --evidence mixed >accepted
  grep -q '"status":"ACCEPTED"' accepted
  echo '{}' >mixed/run-1/unsupported.json
  reject 'mismatched unsupported.json' replay --strict --evidence mixed
)
# Trusted builds compare compiler outputs independently of FileCheck text.
"$gm" verify --pr 42 --base-llc "$llc" --head-llc "$llc" --output comparison >review
grep -q '"format":"NativeReview/v1"' review
grep -q '"NO_GMIR_CHANGE":3' review
grep -Fq "\"main\":\"$main\"" review
# Synthetic revision banners, real llc pipelines and FileCheck obligations.
tree=$(sed -n 's/.*"patchedTree":"\([^"]*\)".*/\1/p' evidence/request.json)
test "${#tree}" = 40
for rev in "$main" "$tree"; do
  cp "$GMIR_CACHE/native-tools/$rev/AMDGPU/llc" "$rev"
done
manifest() {
  python3 -I -S - "$main" "$tree" <<'PY'
from pathlib import Path
import hashlib, json, sys
print(json.dumps({rev: {"AMDGPU": {"path": str(Path(rev).resolve()),
                                  "sha256": hashlib.sha256(Path(rev).read_bytes()).hexdigest()}}
                  for rev in sys.argv[1:]}))
PY
}
manifest >tools
reject '--pr-tools requires' verify --pr 42 --pr-tools tools --base-llc "$llc" --head-llc "$llc"
echo '{}' >empty
reject "missing $main" verify --pr 42 --pr-tools empty
cp "$tree" original
cp "$main" "$tree"
reject 'trusted tool hash mismatch' verify --pr 42 --pr-tools tools
manifest >wrong
reject 'trusted compiler revision mismatch' verify --pr 42 --pr-tools wrong
mv original "$tree"
rc=0
"$gm" verify --pr 42 --pr-tools tools --output pinned --strict-ci >trusted || rc=$?
test "$rc" = 4
grep -q '"trustedLocal":true' trusted
grep -q '"comparison":"patched_refines_main"' trusted
grep -q '"comparison":"main_refines_input"' trusted
grep -q '"comparison":"patched_refines_input"' trusted
grep -q '"PROVED":6' trusted
grep -q '"NO_GMIR_CHANGE":3' trusted
grep -q '"REFUTED":2' trusted
grep -q '"UNSUPPORTED":1' trusted
if grep -Fq "$PWD" pinned/request.json; then exit 1; fi
# A failed compiler must not erase the other input-to-output checks.
cp "$main" good
sed -i '/^exec /c echo "pipeline failed" >&2; exit 1' "$main"
manifest >broken
"$gm" verify --pr 42 --pr-tools broken --diff-only --output partial >failure
mv good "$main"
grep -q '"unsupportedTests":4' failure
grep -q '"comparison":"patched_refines_input"' failure
if grep -q '"comparison":"main_refines_input"' failure; then exit 1; fi
export count=3
reject 'incomplete PR file list' verify --pr 43 --diff-only
unset count
echo conflict >repo/implementation.cpp
(
main=$(commit conflict)
reject PATCH_CONFLICT verify --pr 44 --diff-only
)
# Remove the remote and API. Replay must reapply the entire original patch.
mv repo offline
echo 'exit 1' >>gh.disabled
mv gh.disabled gh
chmod +x gh
for output in pass-mir pass-ir override; do
  "$gm" replay --strict --evidence "$output" >accepted
  grep -q '"status":"ACCEPTED"' accepted
done
echo '; modified' >>pass-ir/run-0/input.ll
reject 'PR input differs' replay --strict --evidence pass-ir
sed -i 's/reg-bank-select/other/g' pass-mir/run-0/request.json
reject 'comparison child request mismatch' replay --strict --evidence pass-mir
"$gm" replay --strict --evidence proofs >accepted
grep -q '"status":"ACCEPTED"' accepted
grep -q '"refuted":4' accepted
grep -q '"libraryChecks":2' accepted
"$gm" replay --strict --evidence batch >accepted
grep -q '"status":"ACCEPTED"' accepted
grep -q '"unsupported":2' accepted
grep -q '"skipped":10' accepted
cp batch/pr-42/request.json saved
sed "s/\"main\":\"$main\"/\"main\":\"$base\"/" saved >batch/pr-42/request.json
reject 'PR main revision mismatch' replay --strict --evidence batch
sed 's/"leanSeconds":90/"leanSeconds":5/' saved >batch/pr-42/request.json
reject 'mixed PR verification modes' replay --strict --evidence batch
mv saved batch/pr-42/request.json
mv batch/pr-42 missing
reject 'missing or invalid PR directory' replay --strict --evidence batch
mv missing batch/pr-42
echo '{}' >batch/report.json
reject 'mismatched report.json' replay --strict --evidence batch
"$gm" replay --strict --evidence evidence >accepted
grep -q '"status":"ACCEPTED"' accepted
grep -q '"libraryChecks":1' accepted
"$gm" replay --strict --evidence equiv >accepted
grep -q '"status":"ACCEPTED"' accepted
grep -q '"refuted":1' accepted
# A valid forward-only request cannot stand in for the reverse proof.
sed 's/v7/v6/;s/"forward":false/"forward":true/' equiv/run-1/request.json >forged
mv forged equiv/run-1/request.json
reject 'comparison child request mismatch' replay --strict --evidence equiv
"$gm" replay --strict --evidence comparison --base-llc "$llc" --head-llc "$llc" >accepted
grep -q '"status":"ACCEPTED"' accepted
reject 'supply --pr-tools' replay --strict --evidence pinned
reject 'supply --pr-tools' replay --strict --evidence evidence --pr-tools tools
"$gm" replay --strict --evidence pinned --pr-tools tools >accepted
grep -q '"status":"ACCEPTED"' accepted
grep -q '"refuted":2' accepted
grep -q '"proven":6' accepted
echo '# modified' >>"$tree"
manifest >changed
reject 'PR compiler digest mismatch' replay --strict --evidence pinned --pr-tools changed
sed 's/G_SUB/G_ADD/' evidence/run-1/input.mir >forged
mv forged evidence/run-1/input.mir
reject 'PR input differs' replay --strict --evidence evidence
git -C offline show "$head:$path/change.mir" >evidence/run-1/input.mir
sed 's/"patchedTree":"[^"]*"/"patchedTree":"forged"/' evidence/request.json >forged
mv forged evidence/request.json
reject 'mismatched request.json' replay --strict --evidence evidence
