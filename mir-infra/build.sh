#!/bin/sh
# Relink the pinned static llc in a private directory. Do not build in the cache.
set -eu
cd "$(dirname "$0")"
here=$PWD
pin=37a1706d0eac1774701a0a44d9fb4fa542f56fde
cache=${GMIR_CACHE:-$HOME/.cache/lean-gmir}
if [ -d "$here/../.build/llvm/out" ]; then LLVM_ROOT=${LLVM_ROOT:-$here/../.build/llvm}; fi
root=${LLVM_ROOT:-$cache/local-builds/$pin}
out=$root/out
src=$root/src/llvm
build=${MIR_BUILD:-$here/../.build/mir}
mkdir -p "$build"
build=$(cd "$build" && pwd)
cxx=${CXX:-/usr/bin/c++}
compile() {
  "$cxx" -std=c++17 -O1 -DNDEBUG -fno-rtti -fno-exceptions -I"$out/include" -I"$src/include" -I"$here/llvm" -I"$src/tools/llc/lib" "$@"
}
if [ "${1:-all}" != tools ]; then
  hash=$(cat llvm/*.h llvm/hooks.patch build.sh | shasum -a 256 | cut -d' ' -f1)
  objs=""
  for file in lib/CodeGen/MachineFunctionPass.cpp tools/llc/lib/NewPMDriver.cpp tools/llc/lib/llcdriver.cpp; do
    mkdir -p "$build/$(dirname "$file")"
    git --git-dir="$cache/llvm.git" cat-file blob "$pin:llvm/$file" > "$build/$file"
    cmp "$src/$file" "$build/$file"
  done
  patch -s -d "$build" -p1 < llvm/hooks.patch
  for file in "$build"/lib/CodeGen/*.cpp "$build"/tools/llc/lib/*.cpp; do
    compile "-DMIR_LLVM_PIN=\"$pin\"" "-DMIR_ADAPTER_HASH=\"$hash\"" -c "$file" -o "$file.o" &
    objs="$objs $!"
  done
  for pid in $objs; do wait "$pid"; done
  ninja -C "$out" -t commands bin/llc | grep ' -o bin/llc ' | sed 's/.* -o bin\/llc //;s/ \&\& :$//' > "$build/libs.rsp"
  test -s "$build/libs.rsp"
  (cd "$out" && "$cxx" tools/llc/CMakeFiles/llc.dir/llc.cpp.o "$build"/lib/CodeGen/*.cpp.o "$build"/tools/llc/lib/*.cpp.o @"$build/libs.rsp" -o "$build/mir-llc")
fi
if [ "${1:-all}" != capture ]; then
  objs=""
  pids=""
  for file in src/*.cpp src/Main.check gmir/*.cpp; do
    obj="$build/$(basename "$file").o"
    extra=""
    case "$file" in
      src/Main.check) extra=-DMIR_CHECK_ONLY; file=src/Main.cpp; checker=$obj ;;
      gmir/*) bridge="${bridge:-} $obj" ;;
      src/Align.cpp) search=$obj ;;
      src/Main.cpp) main=$obj ;;
      *) objs="$objs $obj" ;;
    esac
    for dep in "$file" src/*.h gmir/*.h build.sh; do
      if [ ! -f "$obj" ] || [ "$dep" -nt "$obj" ]; then
        compile $extra -I"$here/src" -c "$file" -o "$obj" &
        pids="$pids $!"
        break
      fi
    done
  done
  for pid in $pids; do wait "$pid"; done
  compile "$main" "$search" $objs "$out/lib/libLLVMSupport.a" "$out/lib/libLLVMDemangle.a" -o "$build/mir"
  compile "$checker" $objs "$out/lib/libLLVMSupport.a" "$out/lib/libLLVMDemangle.a" -o "$build/mir-check"
  compile $bridge $objs "$out/lib/libLLVMSupport.a" "$out/lib/libLLVMDemangle.a" -o "$build/gmir-native"
fi
