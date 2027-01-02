#!/bin/sh
# Exercise bootstrap with real Git, CMake and Ninja, and a tiny LLVM substitute.
set -eu
cd "$(dirname "$0")/.."
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
export GMIR_CACHE=$dir/cache MIR_LLVM_REPO=$dir/upstream/.git
unset LLVM_ROOT CFLAGS CXXFLAGS LDFLAGS FAIL_BUILD
mkdir -p "$dir/upstream"/llvm "$dir/main/mir-infra/support"
cp bootstrap.sh clang.sh "$dir/main/mir-infra/"
cp support/llvm_pin.py "$dir/main/mir-infra/support/"
cd "$dir"
for repo in upstream main; do
  git init -q "$repo"
  git -C "$repo" config user.email test@example.org
  git -C "$repo" config user.name Test
done
cat >upstream/llvm/CMakeLists.txt <<'CMAKE'
cmake_minimum_required(VERSION 3.20)
project(TestLLVM C CXX)
file(APPEND "$ENV{GMIR_CACHE}/configured" "configured\n")
foreach(tool llc FileCheck)
  file(WRITE "${CMAKE_BINARY_DIR}/bin/${tool}" "#!/bin/sh\necho LLVM${LLVM_VERSION_SUFFIX}\n")
  file(CHMOD "${CMAKE_BINARY_DIR}/bin/${tool}" PERMISSIONS OWNER_READ OWNER_EXECUTE)
  add_custom_target(${tool} COMMAND test -z "$ENV{FAIL_BUILD}" VERBATIM)
endforeach()
CMAKE
for part in cmake libc third-party; do mkdir "upstream/$part"; touch "upstream/$part/file"; done
git -C upstream add .
git -C upstream commit -qm llvm
echo "pin=$(git -C upstream rev-parse HEAD)" >main/mir-infra/build.sh
git -C main add .
git -C main commit -qm bootstrap
for name in first second retry explicit; do git -C main worktree add -q --detach "../$name"; done
bootstrap() {
  sh "$1/mir-infra/bootstrap.sh" llvm >"$1.log" 2>&1 || { cat "$1.log" >&2; return 1; }
}

if MIR_LLVM_REPO=missing bootstrap first 2>/dev/null; then exit 1; fi
test ! -L first/.build/llvm
test -z "$(find cache/local-builds -name 'src.*')"
bootstrap first &
pid=$!
bootstrap second
wait "$pid"
test -L first/.build/llvm
test first/.build/llvm -ef second/.build/llvm
test "$(wc -l <cache/configured)" -eq 1
bootstrap first
test "$(wc -l <cache/configured)" -eq 1

# Different settings need another build. A failed build must not publish it.
if CXXFLAGS=-DOTHER FAIL_BUILD=1 bootstrap retry 2>/dev/null; then exit 1; fi
test ! -L retry/.build/llvm
CXXFLAGS=-DOTHER bootstrap retry
test ! first/.build/llvm -ef retry/.build/llvm
if CXXFLAGS=-DOTHER bootstrap first 2>/dev/null; then exit 1; fi
if bootstrap retry 2>/dev/null; then exit 1; fi
CXXFLAGS=-DOTHER bootstrap retry
test "$(wc -l <cache/configured)" -eq 3

bootstrap main
test -d main/.build/llvm && test ! -L main/.build/llvm
LLVM_ROOT=main/.build/llvm bootstrap explicit
test explicit/.build/llvm -ef main/.build/llvm
echo wrong >main/.build/llvm/source-pin
if bootstrap explicit 2>/dev/null; then exit 1; fi
test "$(wc -l <cache/configured)" -eq 4
