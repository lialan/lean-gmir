# Tools in a fresh test directory are only executed or renamed. Keep their
# actual paths inside that directory even when a build replaces the originals.
stage_tool() {
  ln -L "$1" "$2" 2>/dev/null || cp "$1" "$2"
}

# Both suites move mir out of the search path for strict replay. Drop only
# staged tools on success so that reports and evidence stay available.
remove_tools() {
  rm -f .lake/build/bin/gmir .lake/build/bin/leanchecker disabled-search \
    .build/mir/mir-check .build/mir/gmir-native .build/mir/mir-llc \
    .build/llvm/out/bin/FileCheck disabled-filecheck
}
