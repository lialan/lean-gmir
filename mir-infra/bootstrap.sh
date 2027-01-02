#!/bin/sh
# Recreate the pinned upstream build under the worktree. LLVM's build tooling
# is needed only here. No developer cache or shared source tree is modified.
# With "llvm", stop after the LLVM build. build.sh then builds the rest.
set -eu
case "${1:-all}" in
  llvm|all) ;;
  *) echo "usage: sh bootstrap.sh [all|llvm]" >&2; exit 2 ;;
esac
cd "$(dirname "$0")"
pin=$(python3 -I -S support/llvm_pin.py)
cache=${GMIR_CACHE:-$HOME/.cache/lean-gmir}
repo=${MIR_LLVM_REPO:-$cache/llvm.git}
root=$PWD/../.build/llvm
. ./clang.sh
CC=$(clang_compiler "$root/out" C "${CC:-}" clang)
CXX=$(clang_compiler "$root/out" CXX "${CXX:-}" clang++)
export CC CXX
mkdir -p "$root"
if [ ! -f "$root/source-pin" ]; then
  if [ -e "$root/src" ]; then
    echo 'Use LLVM_ROOT for a pre-existing tree, or bootstrap a fresh worktree.' >&2
    exit 1
  fi
  mkdir "$root/src"
  git --git-dir="$repo" archive -o "$root/sources.tar" "$pin" cmake llvm libc third-party
  tar -xf "$root/sources.tar" -C "$root/src"
  rm "$root/sources.tar"
  echo "$pin" > "$root/source-pin"
fi
test "$(cat "$root/source-pin")" = "$pin"
cmake -G Ninja -S "$root/src/llvm" -B "$root/out" \
  -DCMAKE_BUILD_TYPE=Release '-DCMAKE_CXX_FLAGS_RELEASE=-O0 -DNDEBUG' \
  -DLLVM_INCLUDE_TESTS=OFF -DLLVM_INCLUDE_BENCHMARKS=OFF \
  -DLLVM_ENABLE_ASSERTIONS=OFF -DLLVM_ENABLE_ZSTD=OFF -DLLVM_ENABLE_ZLIB=OFF \
  '-DLLVM_TARGETS_TO_BUILD=AArch64;AMDGPU;RISCV;X86;ARM;Mips' \
  -DLLVM_APPEND_VC_REV=OFF -DLLVM_FORCE_VC_REVISION="$pin" -DLLVM_VERSION_SUFFIX="-gmir-$pin"
ninja -C "$root/out" -j "${JOBS:-2}" llc FileCheck
if [ "${1:-all}" = llvm ]; then exit 0; fi
LLVM_ROOT="$root" MIR_LLVM_REPO="$repo" sh build.sh
