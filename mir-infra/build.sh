#!/bin/sh
# Relink the pinned static llc in a private directory. Leave LLVM untouched.
set -eu
cd "$(dirname "$0")"
here=$PWD
pin=37a1706d0eac1774701a0a44d9fb4fa542f56fde
cache=${GMIR_CACHE:-$HOME/.cache/lean-gmir}
repo=${MIR_LLVM_REPO:-$cache/llvm.git}
if [ -d "$here/../.build/llvm/out" ]; then LLVM_ROOT=${LLVM_ROOT:-$here/../.build/llvm}; fi
root=${LLVM_ROOT:-$cache/local-builds/$pin}
root=$(cd "$root" && pwd -P)
out=$root/out
src=$root/src/llvm
# Keep local paths relative so ccache can reuse objects across checkouts.
build=${MIR_BUILD:-../.build/mir}
mkdir -p "$build"
. ./clang.sh
cxx=$(clang_compiler "$out" CXX "${CXX:-}" clang++)
action=${1:-all}
case "$action" in
  prepare|capture|tools|all) ;;
  *) echo "usage: sh build.sh [all|prepare|capture|tools]" >&2; exit 2 ;;
esac

# Keep Ninja inputs stable across invocations.
publish() {
  if cmp -s "$1.new" "$1"; then
    rm "$1.new"
  else
    mv "$1.new" "$1"
  fi
}

# No single executable depends on all sources. Record the start of each
# successful full build for the package freshness check.
if [ "$action" = all ]; then touch "$build/complete.new"; fi
if [ "$action" != tools ]; then
  hash=$(cat llvm/*.h llvm/hooks.patch build.sh | shasum -a 256 | cut -d' ' -f1)
  files="lib/CodeGen/MIRParser/MIRParser.cpp lib/CodeGen/MIRParser/MIParser.cpp
         lib/CodeGen/MachineFunctionPass.cpp tools/llc/lib/NewPMDriver.cpp tools/llc/lib/llcdriver.cpp
         lib/Support/SHA256.cpp"
  staging=$(mktemp -d "$build/patch.XXXXXXXX")
  trap 'rm -rf "$staging"' EXIT
  for file in $files; do
    mkdir -p "$staging/$(dirname "$file")" "$build/$(dirname "$file")"
    git --git-dir="$repo" cat-file blob "$pin:llvm/$file" > "$staging/$file"
    cmp "$src/$file" "$staging/$file"
  done
  patch -s -d "$staging" -p1 < llvm/hooks.patch
  for file in $files; do
    mv "$staging/$file" "$build/$file.new"
    publish "$build/$file"
  done
fi

if [ "$action" != prepare ]; then
  ninja -C "$out" -t commands bin/llc | grep ' -o bin/llc ' |
    sed 's/.* -o bin\/llc //;s/ \&\& :$//' > "$build/libs.rsp.new"
  test -s "$build/libs.rsp.new"
  publish "$build/libs.rsp"
fi
if [ "$action" = tools ] || [ "$action" = all ]; then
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
  publish "$rules"
  # AsmParser pulls in compression support and its platform dependencies.
  sed 's/.*libLLVMDemangle.a //' "$build/libs.rsp" > "$build/system.rsp.new"
  publish "$build/system.rsp"
fi

# Quote each compiler argument for the shell, then escape Ninja's dollars.
ninja_command() {
  printf '%s\n' "$@" | sed "s/'/'\\\\''/g; s/^/'/; s/$/'/" | sed 's/\$/$$/g' | tr '\n' ' '
}

# Use the system linker on platforms without ELF LLD.
lld=
objcopy=
if [ "$(uname -s)" = Linux ]; then
  lld=$(command -v ld.lld || :)
  objcopy=$(command -v objcopy || :)
fi
compiler=$(command -v "$cxx")
linker=${lld:-$("$compiler" -print-prog-name=ld)}
linker=$(command -v "$linker")
{
  printf 'builddir = %s\n' "$build" | sed 's/\$/$$/g'
  printf 'rule compile\n  command = '
  if command -v ccache >/dev/null 2>&1; then printf 'ccache '; fi
  ninja_command "$compiler" -std=c++17 -O1 -DNDEBUG -fno-rtti -fno-exceptions \
    -I"$out/include" -I"$src/include" -Illvm -I"$src/tools/llc/lib" "-DMIR_LLVM_PIN=\"$pin\""
  echo '$extra -MD -MF $out.d -MQ $out -c $in -o $out.tmp && test -s $out.d && mv $out.tmp $out'
  echo '  depfile = $out.d'
  echo '  deps = gcc'
  echo '  description = CXX $out'
  printf 'rule link\n  command = '
  ninja_command python3 -I -S link.py "$cache/native" "$out" "$compiler" "$linker" "$objcopy"
  echo '$out $in'
  echo '  depfile = $out.d'
  echo '  deps = gcc'
  echo '  description = LINK $out'

  if [ "$action" != tools ]; then
    printf 'capture = '
    ninja_command -I"$src/lib/CodeGen/MIRParser" -I"$src/lib/Target/AMDGPU" \
      -I"$out/lib/Target/AMDGPU" -I"$src/lib/Target/AArch64" \
      -I"$out/lib/Target/AArch64" "-DMIR_ADAPTER_HASH=\"$hash\""
    echo
    capture=""
    for file in $files; do
      echo "build \$builddir/$file.o: compile \$builddir/$file | $compiler"
      # Capture hashes every byte it writes. LLVM builds SHA256.cpp at -O0.
      case "$file" in
        lib/Support/SHA256.cpp) echo '  extra = -O2' ;;
        *) echo '  extra = $capture' ;;
      esac
      capture="$capture \$builddir/$file.o"
    done
    if [ "$action" != prepare ]; then
      debug=""
      if [ -n "$objcopy" ]; then debug=' | $builddir/mir-llc.debug'; fi
      # Override archive copies with the patched objects.
      echo "build \$builddir/mir-llc$debug: link $out/tools/llc/CMakeFiles/llc.dir/llc.cpp.o $capture \$builddir/libs.rsp | link.py $compiler $linker $objcopy"
    fi
  fi

  if [ "$action" = tools ] || [ "$action" = all ]; then
    objs=""
    if [ "$action" = all ] || [ -f "$build/lib/Support/SHA256.cpp.o" ]; then
      objs='$builddir/lib/Support/SHA256.cpp.o'
    fi
    bridge=""
    printf 'includes = '
    ninja_command -I"$build" -I"$out/lib/Target/AArch64" -Isrc
    echo
    for file in src/*.cpp src/Main.check gmir/*.cpp; do
      obj="\$builddir/${file##*/}.o"
      extra=""
      case "$file" in
        src/Main.check) extra=-DMIR_CHECK_ONLY; file=src/Main.cpp; checker=$obj ;;
        gmir/*) bridge="$bridge $obj" ;;
        src/Align.cpp) search=$obj ;;
        src/Main.cpp) main=$obj ;;
        *) objs="$objs $obj" ;;
      esac
      echo "build $obj: compile $file | $compiler"
      echo "  extra = \$includes $extra"
    done
    libs="$out/lib/libLLVMSupport.a $out/lib/libLLVMDemangle.a"
    echo "build \$builddir/mir: link $main $search $objs $libs | link.py $compiler $linker"
    echo "build \$builddir/mir-check: link $checker $objs $libs | link.py $compiler $linker"
    libs=""
    for lib in TableGen AsmParser Core Remarks BitstreamReader Option BinaryFormat TargetParser Support Demangle; do
      libs="$libs $out/lib/libLLVM$lib.a"
    done
    echo "build \$builddir/gmir-native: link $bridge $objs $libs \$builddir/system.rsp | link.py $compiler $linker"
  fi
} > "$build/tools.ninja"
ninja -f "$build/tools.ninja" -j "${JOBS:-3}"
if [ "$action" = all ]; then mv "$build/complete.new" "$build/complete"; fi
