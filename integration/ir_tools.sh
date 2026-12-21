#!/usr/bin/env bash
# Build llvm-as and llvm-dis of the pinned LLVM revision. integration/target.py reads the target
# description of a snapshot from the module text that these two tools print.
#
#   integration/ir_tools.sh LLVM_SOURCE_CHECKOUT [OUTPUT]
#
# LLVM_SOURCE_CHECKOUT is any git repository that contains the pinned commit. It is only read.
# OUTPUT defaults to ${XDG_CACHE_HOME:-~/.cache}/lean-gmir/ir-tools/PIN. Set GMIR_IR_TOOLS to OUTPUT
# when it is somewhere else. A pinned LLVM_BUILD_DIR with these tools serves too.
set -euo pipefail
pin=37a1706d0eac1774701a0a44d9fb4fa542f56fde
source=${1:?usage: integration/ir_tools.sh LLVM_SOURCE_CHECKOUT [OUTPUT]}
output=${2:-${XDG_CACHE_HOME:-$HOME/.cache}/lean-gmir/ir-tools/$pin}
if [[ -e "$output" && ! -f "$output/include/llvm/Support/VCSRevision.h" && -n "$(ls -A "$output")" ]]; then
  echo "$output exists and is not a directory of this script" >&2
  exit 1
fi
[[ $(git -C "$source" rev-parse --verify "$pin^{commit}") == "$pin" ]]
work=$(mktemp -d "${TMPDIR:-/tmp}/gmir-ir-tools.XXXXXX")
trap 'rm -rf "$work"' EXIT
git -C "$source" archive "$pin" cmake llvm third-party libc | tar -x -C "$work"
cmake -G Ninja -S "$work/llvm" -B "$work/out" -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_C_COMPILER=clang -DCMAKE_CXX_COMPILER=clang++ -DLLVM_USE_LINKER=lld \
  -DLLVM_TARGETS_TO_BUILD="AMDGPU;AArch64" -DLLVM_INCLUDE_TESTS=OFF -DLLVM_INCLUDE_BENCHMARKS=OFF \
  -DLLVM_ENABLE_ZSTD=OFF -DLLVM_ENABLE_ZLIB=OFF -DLLVM_FORCE_VC_REVISION="$pin" > "$work/cmake.log"
ninja -C "$work/out" llvm-as llvm-dis > "$work/ninja.log"
grep -q "$pin" "$work/out/include/llvm/Support/VCSRevision.h"
mkdir -p "$output.tmp/bin" "$output.tmp/include/llvm/Support"
cp "$work/out/bin/llvm-as" "$work/out/bin/llvm-dis" "$output.tmp/bin/"
cp "$work/out/include/llvm/Support/VCSRevision.h" "$output.tmp/include/llvm/Support/"
rm -rf "$output"
mv "$output.tmp" "$output"
echo "$output"
