#!/bin/sh
# With "llvm", stop after the LLVM build. build.sh then builds the rest.
set -eu
action=${1:-all}
case "$action" in
  llvm|all) ;;
  *) echo "usage: sh bootstrap.sh [all|llvm]" >&2; exit 2 ;;
esac
if [ -n "${LLVM_ROOT:-}" ]; then LLVM_ROOT=$(cd "$LLVM_ROOT" && pwd -P); fi
cd "$(dirname "$0")"
pin=$(python3 -I -S support/llvm_pin.py)
cache=${GMIR_CACHE:-$HOME/.cache/lean-gmir}
repo=${MIR_LLVM_REPO:-$cache/llvm.git}
tree=$PWD/../.build/llvm
root=${LLVM_ROOT:-$tree}
. ./clang.sh
CC=$(clang_compiler "$root/out" C "${CC:-}" clang)
CXX=$(clang_compiler "$root/out" CXX "${CXX:-}" clang++)
export CC CXX
set -- -DCMAKE_BUILD_TYPE=Release '-DCMAKE_CXX_FLAGS_RELEASE=-O0 -DNDEBUG' \
  -DLLVM_INCLUDE_TESTS=OFF -DLLVM_INCLUDE_BENCHMARKS=OFF \
  -DLLVM_ENABLE_ASSERTIONS=OFF -DLLVM_ENABLE_ZSTD=OFF -DLLVM_ENABLE_ZLIB=OFF \
  '-DLLVM_TARGETS_TO_BUILD=AArch64;AMDGPU;RISCV;X86;ARM;Mips' \
  -DLLVM_APPEND_VC_REV=OFF -DLLVM_FORCE_VC_REVISION="$pin" -DLLVM_VERSION_SUFFIX="-gmir-$pin"

build_llvm() {
  mkdir -p "$root"
  if [ ! -f "$root/source-pin" ]; then
    if [ -e "$root/src" ]; then
      echo 'Use LLVM_ROOT for a pre-existing tree, or bootstrap a fresh worktree.' >&2
      exit 1
    fi
    staging=$(mktemp -d "$root/src.XXXXXXXX")
    trap 'rm -rf "$staging"' EXIT
    git --git-dir="$repo" archive -o "$staging/sources.tar" "$pin" cmake llvm libc third-party
    tar -xf "$staging/sources.tar" -C "$staging"
    rm "$staging/sources.tar"
    mv "$staging" "$root/src"
    trap - EXIT
    echo "$pin" > "$root/source-pin"
  fi
  test "$(cat "$root/source-pin")" = "$pin"
  cmake -G Ninja -S "$root/src/llvm" -B "$root/out" "$@"
  ninja -C "$root/out" -j "${JOBS:-2}" llc FileCheck
}

# Keep standalone checkouts (including CI's archive) self-contained. A new
# linked worktree can outlive any sibling, so never link into another checkout.
if [ -z "${LLVM_ROOT:-}" ] && [ ! -L "$tree" ]; then
  if [ ! -e "$tree" ] && [ -f ../.git ] && [ -f "$(git rev-parse --git-path commondir)" ]; then
    key=$({
      printf '%s\n' "$@" "$(command -v "$CC")" "$(command -v "$CXX")" \
        "${CFLAGS:-}" "${CXXFLAGS:-}" "${LDFLAGS:-}"
      "$CC" --version
      "$CXX" --version
    } | git hash-object --stdin)
    mkdir -p "$cache/local-builds"
    root=$(cd "$cache/local-builds" && pwd -P)/$pin-$key
    # CMake records absolute paths. Build in place, and publish only on success.
    # The shell keeps the locked file description open after Python exits.
    exec 9>"$root.lock"
    python3 -I -S -c 'import fcntl; fcntl.flock(9, fcntl.LOCK_EX)'
    if [ ! -f "$root/complete" ]; then
      build_llvm "$@"
      touch "$root/complete"
    fi
    exec 9>&-
  else
    build_llvm "$@"
  fi
fi

if [ -n "${LLVM_ROOT:-}" ] || [ -L "$tree" ] || [ "$root" != "$tree" ]; then
  # Treat shared builds as read-only, including manually configured symlinks.
  test "$(cat "$root/source-pin")" = "$pin"
  test -d "$root/src/llvm" && test -f "$root/out/build.ninja" || exit 1
  for exe in llc FileCheck; do
    "$root/out/bin/$exe" --version | grep -Fq -- "-gmir-$pin"
  done
  for option in "$@" "-DCMAKE_C_FLAGS=${CFLAGS:-}" "-DCMAKE_CXX_FLAGS=${CXXFLAGS:-}" \
    "-DCMAKE_EXE_LINKER_FLAGS=${LDFLAGS:-}"; do
    sed 's/:[A-Z_]*=/=/' "$root/out/CMakeCache.txt" | grep -Fxq -- "${option#-D}" || {
      echo "Incompatible LLVM build in $root, expected $option" >&2
      exit 1
    }
  done
  if [ ! "$tree" -ef "$root" ]; then
    mkdir -p ../.build
    python3 -I -S -c 'import os, sys; os.symlink(*sys.argv[1:])' "$root" "$tree"
  fi
fi
if [ "$action" = llvm ]; then exit 0; fi
LLVM_ROOT="$root" MIR_LLVM_REPO="$repo" sh build.sh
