#!/bin/sh
# Exercise the real archive and cache code without building LLVM.
set -eu
script=$(cd "$(dirname "$0")/.." && pwd)/build-pr.sh
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
git init -q repo
for dir in cmake llvm third-party libc; do
  mkdir "repo/$dir"
  touch "repo/$dir/file"
done
git -C repo add .
revision=$(git -C repo write-tree)
cache="$tmp/native-tools/$revision"
cat > bwrap <<'MOCK'
#!/bin/sh
set -eu
case "$*" in
  *" -- ninja "*)
    echo build >>builds
    sleep 0.2
    exit "${fail:-0}" ;;
  *" -- cat out/bin/llc") head -c 786432 /dev/zero ;;
esac
MOCK
chmod +x bwrap
export PATH="$tmp:$PATH"
unset GMIR_PR_CACHE_MIB
build() {
  sh "$script" "$tmp/repo/.git" "$revision" "$1" "$cache/$1"
}
build AMDGPU &
first=$!
build AMDGPU
wait "$first"
test "$(wc -l <builds)" -eq 1
test -x "$cache/AMDGPU/llc"
# A hit remains usable at the limit. A miss must fail before the build.
export GMIR_PR_CACHE_MIB=0
build AMDGPU
if build ARM 2>error; then exit 1; fi
grep -q GMIR_PR_CACHE_MIB error
test "$(wc -l <builds)" -eq 1
# Two different concurrent builds fit separately. Only one can publish.
export GMIR_PR_CACHE_MIB=2
build ARM 2>arm.log &
first=$!
build X86 2>x86.log &
second=$!
success=0
wait "$first" && success=$((success + 1))
wait "$second" && success=$((success + 1))
test "$success" -eq 1
grep -q GMIR_PR_CACHE_MIB arm.log x86.log
test -x "$cache/AMDGPU/llc"
unset GMIR_PR_CACHE_MIB
if fail=1 build Mips; then exit 1; fi
test ! -e "$cache/Mips/llc"
test -z "$(find "$cache" -name 'build.*' -print)"
build Mips
test -x "$cache/Mips/llc"
