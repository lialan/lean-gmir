#!/bin/sh
# Relink the pinned static llc in a private directory. Do not build in the cache.
set -eu
cd "$(dirname "$0")"
here=$PWD
pin=37a1706d0eac1774701a0a44d9fb4fa542f56fde
cache=${GMIR_CACHE:-$HOME/.cache/lean-gmir}
repo=${MIR_LLVM_REPO:-$cache/llvm.git}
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
case "${1:-all}" in
  prepare|capture|tools|all) ;;
  *) echo "usage: sh build.sh [all|prepare|capture|tools]" >&2; exit 2 ;;
esac
if [ "${1:-all}" != tools ]; then
  hash=$(cat llvm/*.h llvm/hooks.patch build.sh | shasum -a 256 | cut -d' ' -f1)
  objs=""
  files="lib/CodeGen/MIRParser/MIRParser.cpp lib/CodeGen/MIRParser/MIParser.cpp
         lib/CodeGen/MachineFunctionPass.cpp tools/llc/lib/NewPMDriver.cpp tools/llc/lib/llcdriver.cpp
         lib/Support/SHA256.cpp"
  for file in $files; do
    mkdir -p "$build/$(dirname "$file")"
    git --git-dir="$repo" cat-file blob "$pin:llvm/$file" > "$build/$file"
    cmp "$src/$file" "$build/$file"
  done
  patch -s -d "$build" -p1 < llvm/hooks.patch
  for file in $files; do
    # The capture hashes each byte that it writes. The LLVM archives have this file at -O0.
    speed=""
    case "$file" in lib/Support/SHA256.cpp) speed=-O2 ;; esac
    file="$build/$file"
    compile $speed -I"$src/lib/CodeGen/MIRParser" -I"$src/lib/Target/AMDGPU" -I"$out/lib/Target/AMDGPU" -I"$src/lib/Target/AArch64" -I"$out/lib/Target/AArch64" "-DMIR_LLVM_PIN=\"$pin\"" "-DMIR_ADAPTER_HASH=\"$hash\"" -c "$file" -o "$file.o" &
    objs="$objs $!"
  done
  for pid in $objs; do wait "$pid"; done
  if [ "${1:-all}" = prepare ]; then exit 0; fi
  ninja -C "$out" -t commands bin/llc | grep ' -o bin/llc ' | sed 's/.* -o bin\/llc //;s/ \&\& :$//' > "$build/libs.rsp"
  test -s "$build/libs.rsp"
  # The objects come before the archives. Then the linker does not take the archive copy of a file.
  (cd "$out" && "$cxx" tools/llc/CMakeFiles/llc.dir/llc.cpp.o "$build"/lib/CodeGen/MIRParser/*.cpp.o "$build"/lib/CodeGen/*.cpp.o "$build"/tools/llc/lib/*.cpp.o "$build"/lib/Support/SHA256.cpp.o @"$build/libs.rsp" -o "$build/mir-llc.new")
  # Each capture hashes the entire executable. Keep the symbols available
  # to debuggers without reading them on every import.
  if [ "$(uname -s)" = Linux ] && command -v objcopy >/dev/null 2>&1; then
    (cd "$build" && objcopy --only-keep-debug mir-llc.new mir-llc.debug &&
      objcopy --strip-all --add-gnu-debuglink=mir-llc.debug mir-llc.new)
  fi
  mv "$build/mir-llc.new" "$build/mir-llc"
fi
if [ "${1:-all}" != capture ]; then
  # Release llc accepts numeric combiner rule IDs. Reuse TableGen's name
  # matchers from the very same LLVM build without registering its options.
  rules="$build/CombinerRules.inc"
  matcher() {
    table="$out/lib/Target/$1/${1}Gen${2}.inc"
    sed -n '/^static std::optional<uint64_t> getRuleIdxForIdentifier(/,/^}/p' "$table" |
      sed -e '/^#ifndef NDEBUG$/d' -e '/^#endif .*ifndef NDEBUG$/d' \
          -e "s/getRuleIdxForIdentifier/$3/"
  }
  {
    matcher AArch64 PreLegalizeGICombiner aarch64PreRule
    matcher AArch64 O0PreLegalizeGICombiner aarch64O0Rule
    matcher AArch64 PostLegalizeGICombiner aarch64PostRule
    matcher AArch64 PostLegalizeGILowering aarch64LoweringRule
    matcher AMDGPU PreLegalizeGICombiner amdgpuPreRule
    matcher AMDGPU PostLegalizeGICombiner amdgpuPostRule
    matcher AMDGPU RegBankGICombiner amdgpuRegBankRule
    matcher RISCV PreLegalizeGICombiner riscvPreRule
    matcher RISCV O0PreLegalizeGICombiner riscvO0Rule
    matcher RISCV PostLegalizeGICombiner riscvPostRule
    matcher X86 PreLegalizeGICombiner x86PreRule
    matcher X86 PostLegalizeGICombiner x86PostRule
  } > "$rules.new"
  test "$(grep -c '^  switch (RuleIdentifier.size())' "$rules.new")" -eq 12
  if ! cmp -s "$rules.new" "$rules"; then
    mv "$rules.new" "$rules"
  else
    rm "$rules.new"
  fi
  objs=""
  # Review hashes whole compiler binaries. Link capture's -O2 object before
  # libLLVMSupport, or use the archive on a clean tools-only build.
  if [ -f "$build/lib/Support/SHA256.cpp.o" ]; then
    objs="lib/Support/SHA256.cpp.o"
  fi
  bridge=""
  pids=""
  count=0
  for file in src/*.cpp src/Main.check gmir/*.cpp; do
    obj="$(basename "$file").o"
    extra=""
    case "$file" in
      src/Main.check) extra=-DMIR_CHECK_ONLY; file=src/Main.cpp; checker=$obj ;;
      gmir/*) bridge="${bridge:-} $obj" ;;
      src/Align.cpp) search=$obj ;;
      src/Main.cpp) main=$obj ;;
      *) objs="$objs $obj" ;;
    esac
    obj="$build/$obj"
    generated=""
    if [ "$file" = gmir/CombinerRules.cpp ]; then generated=$rules; fi
    for dep in "$file" src/*.h gmir/*.h llvm/Preserved.h build.sh "${generated:-$file}"; do
      if [ ! -f "$obj" ] || [ "$dep" -nt "$obj" ]; then
        compile $extra -I"$build" -I"$out/lib/Target/AArch64" -I"$here/src" -c "$file" -o "$obj" &
        pids="$pids $!"
        count=$((count+1))
        if [ "$count" -ge "${JOBS:-3}" ]; then
          for pid in $pids; do wait "$pid"; done
          count=0
          pids=""
        fi
        break
      fi
    done
  done
  for pid in $pids; do wait "$pid"; done
  cd "$build"
  compile "$main" "$search" $objs "$out/lib/libLLVMSupport.a" "$out/lib/libLLVMDemangle.a" -o "$build/mir"
  compile "$checker" $objs "$out/lib/libLLVMSupport.a" "$out/lib/libLLVMDemangle.a" -o "$build/mir-check"
  libs=""
  for lib in TableGen AsmParser Core Remarks BitstreamReader Option BinaryFormat TargetParser Support Demangle; do
    libs="$libs $out/lib/libLLVM$lib.a"
  done
  # AsmParser pulls in compression support and its platform dependencies.
  ninja -C "$out" -t commands bin/llc | grep ' -o bin/llc ' | sed 's/.*libLLVMDemangle.a //;s/ && :$//' > "$build/system.rsp"
  compile $bridge $objs $libs @"$build/system.rsp" -o "$build/gmir-native"
fi
