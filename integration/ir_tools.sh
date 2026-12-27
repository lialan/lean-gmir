#!/usr/bin/env bash
# Build llvm-as and llvm-dis of the pinned LLVM revision. integration/target.py reads the target
# description of a snapshot from the module text that these two tools print.
#
#   integration/ir_tools.sh LLVM_SOURCE_CHECKOUT [OUTPUT]
#
# LLVM_SOURCE_CHECKOUT is any git repository that contains the pinned commit. It is only read.
# OUTPUT defaults to ${XDG_CACHE_HOME:-~/.cache}/lean-gmir/ir-tools/PIN. Set GMIR_IR_TOOLS to OUTPUT
# when it is somewhere else. A pinned LLVM_BUILD_DIR with these tools serves too.
#
# An existing OUTPUT is replaced only if it is empty, or if it has exactly the files of this script and its record
# `ir_tools.sha256` agrees with them. Remove a directory without this record yourself.
set -euo pipefail
pin=37a1706d0eac1774701a0a44d9fb4fa542f56fde
source=${1:?usage: integration/ir_tools.sh LLVM_SOURCE_CHECKOUT [OUTPUT]}
output=${2:-${XDG_CACHE_HOME:-$HOME/.cache}/lean-gmir/ir-tools/$pin}

files=(bin/llvm-as bin/llvm-dis include/llvm/Support/VCSRevision.h)
record=ir_tools.sha256
dirs=(bin include include/llvm include/llvm/Support)

sums() {
  (cd "$1" && sha256sum -- "${files[@]}")
}

# Verify the required entries by type, then allow no others. A newline in
# an unexpected name can only increase the count, never hide an entry.
owned_or_empty() (
  local count path actual
  cd -- "$output" || return 1
  count=$(find . -mindepth 1 -print | wc -l) || return 1
  (( count == 0 )) && return 0
  (( count == ${#dirs[@]} + ${#files[@]} + 1 )) || return 1
  for path in "${dirs[@]}"; do
    [[ -d "$path" && ! -L "$path" ]] || return 1
  done
  for path in "${files[@]}" "$record"; do
    [[ -f "$path" && ! -L "$path" ]] || return 1
  done
  actual=$(sums .) || return 1
  [[ "$actual" == "$(<"$record")" ]]
)

# Stop if OUTPUT exists and is not an empty directory or a complete directory of this script.
check_output() {
  if [[ ! -e "$output" && ! -L "$output" ]]; then
    return
  fi
  if [[ -d "$output" && ! -L "$output" ]] && owned_or_empty; then
    return
  fi
  echo "$output exists and is not a directory of this script" >&2
  exit 1
}

check_output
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
# Collect the files in a new directory next to OUTPUT, so that the last step is only a rename.
mkdir -p "$(dirname "$output")"
staged=$(mktemp -d "$output.XXXXXX")
trap 'rm -rf "$work" "$staged"' EXIT
mkdir -p "$staged/new/bin" "$staged/new/include/llvm/Support"
cp "$work/out/bin/llvm-as" "$work/out/bin/llvm-dis" "$staged/new/bin/"
cp "$work/out/include/llvm/Support/VCSRevision.h" "$staged/new/include/llvm/Support/"
sums "$staged/new" > "$staged/$record"
mv "$staged/$record" "$staged/new/"
check_output # The build takes minutes. OUTPUT can have other files now.
if [[ -e "$output" ]]; then
  mv "$output" "$staged/old"
fi
mv "$staged/new" "$output"
echo "$output"
