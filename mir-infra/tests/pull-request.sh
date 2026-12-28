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
  */commits/main) echo "{\"sha\":\"$main\"}" ;;
  */compare/*) echo "{\"merge_base_commit\":{\"sha\":\"$base\"}}" ;;
  */pulls/*/files*)
    echo '[[{"filename":"implementation.cpp","status":"modified"},{"filename":"llvm/test/CodeGen/AMDGPU/change.mir","status":"added"}]]' ;;
  */pulls/*)
    echo "{\"head\":{\"sha\":\"$head\"},\"base\":{\"sha\":\"$base\"},\"changed_files\":${count:-2}}" ;;
  *) exit 1 ;;
esac
API
chmod +x gh
rc=0
"$gm" verify --pr 42 --output evidence --strict-ci >result || rc=$?
test "$rc" = 4
grep -q '"REFUTED":2' result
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
  grep -Fq "$reason" err
}
# Trusted builds compare compiler outputs independently of FileCheck text.
"$gm" verify --pr 42 --base-llc "$llc" --head-llc "$llc" --output comparison >review
grep -q '"format":"NativeReview/v1"' review
grep -q '"NO_GMIR_CHANGE":3' review
grep -Fq "\"main\":\"$main\"" review
export count=3
reject 'incomplete PR file list' verify --pr 43 --diff-only
unset count
echo conflict >repo/implementation.cpp
main=$(commit conflict)
reject PATCH_CONFLICT verify --pr 44 --diff-only
# Remove the remote and API. Replay must reapply the entire original patch.
mv repo offline
echo 'exit 1' >>gh.disabled
mv gh.disabled gh
chmod +x gh
"$gm" replay --strict --evidence evidence >accepted
grep -q '"status":"ACCEPTED"' accepted
grep -q '"libraryChecks":1' accepted
"$gm" replay --strict --evidence comparison --base-llc "$llc" --head-llc "$llc" >accepted
grep -q '"status":"ACCEPTED"' accepted
sed 's/G_SUB/G_ADD/' evidence/run-0/input.mir >forged
mv forged evidence/run-0/input.mir
reject 'PR input differs' replay --strict --evidence evidence
git -C offline show "$head:$path/change.mir" >evidence/run-0/input.mir
sed 's/"patchedTree":"[^"]*"/"patchedTree":"forged"/' evidence/request.json >forged
mv forged evidence/request.json
reject 'mismatched request.json' replay --strict --evidence evidence
