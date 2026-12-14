#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
bash integration/setup.sh --check
: "${LLVM_BUILD_DIR:?set LLVM_BUILD_DIR to the pinned LLVM build}"
export PLUGIN_BUILD_DIR="$PWD/.build/plugin"
grep -q 37a1706d0eac1774701a0a44d9fb4fa542f56fde "$LLVM_BUILD_DIR/include/llvm/Support/VCSRevision.h"
cmake -G Ninja -S .consumer -B "$PLUGIN_BUILD_DIR" -DCMAKE_BUILD_TYPE=Release \
  -DLLVM_DIR="$LLVM_BUILD_DIR/lib/cmake/llvm" -DCMAKE_C_COMPILER=clang \
  -DCMAKE_CXX_COMPILER=clang++ -DLLVM_USE_LINKER=lld
ninja -C "$PLUGIN_BUILD_DIR" -j8 gisel-egraph-synth-llc
