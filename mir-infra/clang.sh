# Use the same Clang for LLVM and the objects linked into its tools.
# CMake ignores CC and CXX once it has configured a build directory.
clang_compiler() {
  cached=
  if [ -f "$1/CMakeCache.txt" ]; then
    cached=$(sed -n "s/^CMAKE_${2}_COMPILER:[A-Z]*=//p" "$1/CMakeCache.txt")
  fi
  compiler=${3:-${cached:-$4}}
  if ! "$compiler" --version | grep -q 'clang version '; then
    echo "Clang is required for $2, got $compiler" >&2
    return 1
  fi
  if [ -n "$cached" ] && ! [ "$cached" -ef "$(command -v "$compiler")" ]; then
    echo "LLVM uses $cached. Use that compiler or a clean build directory." >&2
    return 1
  fi
  printf '%s\n' "$compiler"
}
