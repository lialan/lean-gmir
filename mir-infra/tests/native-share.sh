#!/bin/sh
# Run after the default build, with the same LLVM, toolchain and caches.
set -eu
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LLVM_ROOT=${LLVM_ROOT:-$PWD/.build/llvm}
cp -R mir-infra "$tmp/"
cache=${GMIR_CACHE:-$HOME/.cache/lean-gmir}
export MIR_LLVM_REPO=${MIR_LLVM_REPO:-$cache/llvm.git}
cp -R "$cache/native" "$tmp/native"
export GMIR_CACHE=$tmp
build() {
  sh "$tmp/mir-infra/build.sh" "$@" >"$tmp/log" || { cat "$tmp/log"; exit 1; }
}

build
bin=$tmp/.build/mir
for name in mir mir-check gmir-native mir-llc; do
  grep -qx "Restored $name" "$tmp/log"
  cmp ".build/mir/$name" "$bin/$name"
  test ! ".build/mir/$name" -ef "$bin/$name"
done
for mode in prepare capture tools all; do
  build "$mode"
  grep -q 'no work to do' "$tmp/log"
done

if [ -f "$bin/mir-llc.debug" ]; then
  rm "$bin/mir-llc.debug"
  build
  grep -qx 'Restored mir-llc' "$tmp/log"
  cmp .build/mir/mir-llc.debug "$bin/mir-llc.debug"
fi

# Main is built twice. Neither variant belongs to gmir-native or capture.
touch "$tmp/mir-infra/src/Main.cpp"
build
test "$(grep -c ' CXX ' "$tmp/log")" -eq 2
test "$(grep -c ' LINK ' "$tmp/log")" -eq 2
grep -qx 'Restored mir' "$tmp/log"
grep -qx 'Restored mir-check' "$tmp/log"

# Exercise a damaged cache without changing the user's shared tools.
echo invalid >"$GMIR_CACHE/native/mir/mir"
rm "$bin/mir"
build
if grep -qx 'Restored mir' "$tmp/log"; then exit 1; fi
cmp "$bin/mir" .build/mir/mir

# A different object must miss the shared link and leave existing users alone.
ln "$bin/mir" "$tmp/staged"
echo 'int nativeBuildTest() { return 1; }' >>"$tmp/mir-infra/src/Align.cpp"
build
test "$(grep -c ' CXX ' "$tmp/log")" -eq 1
test "$(grep -c ' LINK ' "$tmp/log")" -eq 1
if grep -q Restored "$tmp/log" || cmp -s "$bin/mir" "$tmp/staged"; then exit 1; fi
cmp "$tmp/staged" .build/mir/mir
build
grep -q 'no work to do' "$tmp/log"
