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
# Another process may have published this exact compiler since the
# driver's lookup. Lock the directory so no lock file needs cleanup.
exec 9<"$dest"
flock -w 14400 9
if [ -f "$dest/llc" ]; then exit 0; fi

# Only published compilers count. Evicting one could break strict replay.
cache=$dest/../..
limit=${GMIR_PR_CACHE_MIB:-}
check_space() {
  if [ -z "$limit" ]; then return; fi
  if ! [ "$limit" -ge 0 ] 2>/dev/null; then
    echo 'GMIR_PR_CACHE_MIB must be a nonnegative integer' >&2
    exit 2
  fi
  incoming=$1
  used=0
  set -- "$cache"/*/*/llc
  if [ -f "$1" ]; then
    sizes=$(du -bc -- "$@")
    used=$(printf '%s\n' "$sizes" | awk 'END {print $1}')
  fi
  if [ "$(((used + incoming + 1048575) / 1048576))" -gt "$limit" ]; then
    echo "PR compiler cache would exceed GMIR_PR_CACHE_MIB=$limit" >&2
    exit 1
  fi
}
check_space 1
tmp=$(mktemp -d "$dest/build.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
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
rm "$tmp/src.tar"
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
# Different targets can build in parallel. Serialize their admission so
# two simultaneous publications cannot both take the last free space.
(
  flock -w 60 8
  check_space "$(wc -c <"$tmp/llc")"
  mv "$tmp/llc" "$dest/llc"
) 8<"$cache"
