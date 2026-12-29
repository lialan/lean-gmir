#!/bin/sh
# Build an untrusted LLVM tree. Only the build directory is writable in
# the sandbox. Resolve and export the product inside the same isolation.
set -eu
repo=$1
revision=$2
target=$3
dest=$4
case "$revision" in ''|*[!0-9a-f]*) exit 2 ;; esac
test "${#revision}" = 40
case "$target" in AArch64|AMDGPU|RISCV|X86|ARM|Mips) ;; *) exit 2 ;; esac
umask 077
mkdir -p "$dest"
tmp=$(mktemp -d "$dest/build.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/work"
git --git-dir="$repo" archive -o "$tmp/src.tar" "$revision" cmake llvm third-party libc
# Locate the distribution even when the host command is a package wrapper.
echo 'message("${CMAKE_COMMAND}")' >"$tmp/locate.cmake"
cmake=$(cmake -P "$tmp/locate.cmake" 2>&1)
case "$cmake" in /*/bin/cmake) ;; *) exit 2 ;; esac
dist=${cmake%/bin/cmake}
test -d "$dist/share"
sandbox() {
  bwrap --unshare-all --die-with-parent --new-session --clearenv \
    --setenv PATH /usr/bin --setenv HOME /tmp --ro-bind /usr /usr \
    --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64 \
    --proc /proc --dev /dev --tmpfs /tmp --ro-bind "$dist" /cmake \
    --bind "$tmp/work" /build --chdir /build "$@"
}
sandbox --ro-bind "$tmp/src.tar" /src.tar -- tar -xf /src.tar
sandbox -- /cmake/bin/cmake -G Ninja -S llvm -B out \
  -DCMAKE_C_COMPILER=clang -DCMAKE_CXX_COMPILER=clang++ -DLLVM_USE_LINKER=lld \
  -DCMAKE_BUILD_TYPE=Release '-DCMAKE_CXX_FLAGS_RELEASE=-O0 -DNDEBUG' \
  -DLLVM_INCLUDE_TESTS=OFF -DLLVM_INCLUDE_BENCHMARKS=OFF \
  -DLLVM_ENABLE_ASSERTIONS=OFF -DLLVM_ENABLE_ZLIB=OFF -DLLVM_ENABLE_ZSTD=OFF \
  -DLLVM_TARGETS_TO_BUILD="$target" -DLLVM_APPEND_VC_REV=OFF \
  -DLLVM_FORCE_VC_REVISION="$revision" -DLLVM_VERSION_SUFFIX="-gmir-$revision"
sandbox -- ninja -C out -j "${JOBS:-12}" llc
sandbox -- cat out/bin/llc >"$tmp/llc"
test -s "$tmp/llc"
chmod 700 "$tmp/llc"
mv "$tmp/llc" "$dest/llc"
