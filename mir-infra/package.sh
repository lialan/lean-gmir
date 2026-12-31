#!/bin/sh
# Make a relocatable package from a built checkout, or check an unpacked one.
#
#   sh mir-infra/package.sh [VERSION]   Run after lake build and build.sh.
#   sh mir-infra/package.sh check       Run in the package with gmir on PATH.
#
# The package has the same relative layout as the checkout because gmir finds
# the C++ driver, the Lean library and the bridge from its own location.
set -eu

fail() {
  echo "package.sh: $1" >&2
  exit 1
}

# Use the installed product only. No file of a checkout is necessary.
check() {
  command -v gmir
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
  status=0
  gmir verify examples/xor.mir examples/weak.mir --strict-ci \
    --output "$work/rewrites" >"$work/verify.json" || status=$?
  cat "$work/verify.json"
  # The strict mode returns 4 for a report that has a refutation.
  test "$status" = 4 || fail "gmir verify returned $status, expected 4"
  gmir replay --strict --evidence "$work/rewrites" >"$work/replay.json" ||
    fail "gmir replay rejected the rewrites"
  cat "$work/replay.json"
  # This command also starts the patched llc, mir and mir-check.
  gmir pass tests/gmir/legalize-i8.ll --pass legalizer --strict-ci \
    --output "$work/pass" >"$work/pass.json" || fail "gmir pass failed"
  gmir replay --strict --evidence "$work/pass" >"$work/pass-replay.json" ||
    fail "gmir replay rejected the pass"
  cat "$work/pass-replay.json"
  python3 -I - "$work" <<'PY'
import json
from pathlib import Path
import sys

work = Path(sys.argv[1])
verify, replay, run, again = (json.loads((work / f"{name}.json").read_text())
                              for name in ("verify", "replay", "pass", "pass-replay"))
got = [(row["status"], row["replay"]) for row in verify["results"]]
if got != [("PROVED", "ACCEPTED"), ("REFUTED", "ACCEPTED")]:
    sys.exit(f"unexpected verdicts: {got}")
if replay["status"] != "ACCEPTED" or again["status"] != "ACCEPTED":
    sys.exit("a replay was not accepted")
if run["counts"] != {"PROVED": 2}:
    sys.exit(f"unexpected pass verdicts: {run['counts']}")
with (work / "pass/input.run").open("rb") as stream:
    header = json.loads(stream.read(int.from_bytes(stream.read(4), "big")))
pins = [line for line in Path("PACKAGE").read_text().splitlines() if line.startswith("llvm:")]
if pins != ["llvm: " + header["pin"]]:
    sys.exit("PACKAGE LLVM revision differs from the compiler capture")
print("The package check passed")
PY
}

if [ "${1:-}" = check ]; then
  check
  exit
fi

cd "$(dirname "$0")/.."
commit=$(git rev-parse --verify HEAD)
version=${1:-git-$(git rev-parse --short=12 HEAD)}
case "$version" in
  *[!A-Za-z0-9._-]*|[.-]*) fail "invalid version: $version" ;;
esac
platform="$(uname -s)-$(uname -m)"
test "$platform" = Linux-x86_64 || fail "no package for $platform"
name=lean-gmir-$version-linux-x86_64
out=.build/package
pin=$(python3 -I -S mir-infra/support/llvm_pin.py)
mir=.build/mir
filecheck=.build/llvm/out/bin/FileCheck

# Each file in the package must belong to the recorded commit.
test -z "$(git status --porcelain --untracked-files=no)" ||
  fail "commit the local changes first"
lake build --no-build GMIR RegionCore AMDGCN gmir >/dev/null ||
  fail "run lake build first"
for tool in gmir-native mir mir-check mir-llc; do
  test -x "$mir/$tool" || fail "run sh mir-infra/build.sh first"
done
stale=$(find mir-infra/src mir-infra/gmir mir-infra/build.sh -type f -newer "$mir/gmir-native")
test -z "$stale" || fail "run sh mir-infra/build.sh again. Newer sources: $stale"
stale=$(find mir-infra/llvm -type f -newer "$mir/mir-llc")
test -z "$stale" || fail "run sh mir-infra/build.sh again. Newer sources: $stale"
for tool in "$mir/mir-llc" "$filecheck"; do
  "$tool" --version | grep -q -e "-gmir-$pin" || fail "$tool is not from LLVM $pin"
done

mkdir -p "$out"
stage=$(mktemp -d "$out/stage.XXXXXX")
trap 'rm -rf "$stage"' EXIT
root=$stage/$name
mkdir -p "$root/bin" "$root/.lake/build/bin" "$root/.build/mir" \
  "$root/.build/llvm/out/bin" "$root/licenses"

# The driver hashes the Lean sources into each certificate. Lake reads the
# project files. The other sources let a user read and rebuild the library.
set -- lean-toolchain lakefile.toml lake-manifest.json GMIR.lean GMIR \
  AMDGCN.lean region-core/lean Main.lean MainCore.lean tests/Trust.lean \
  mir-infra/lean_bridge.py mir-infra/build-pr.sh mir-infra/package.sh \
  examples tests/gmir/legalize-i8.ll README.md mir-infra/README.md
for file in LICENSE LICENSE-LLVM.txt THIRD-PARTY-NOTICES.md docs/install.md \
  docs/reference.md docs/supported.md \
  docs/verification-scope.md docs/opcode-matrix.md docs/opcode-matrix.json; do
  if git cat-file -e "$commit:$file" 2>/dev/null; then set -- "$@" "$file"; fi
done
git archive --format=tar "$commit" -- "$@" | tar -xf - -C "$root"

cp .lake/build/bin/gmir "$root/.lake/build/bin/"
ln -s ../.lake/build/bin/gmir "$root/bin/gmir"
# Lean and leanchecker read only the compiled modules. The roots of the two
# executables are linked into them and are not part of the checked library.
(cd .lake/build && find lib/lean -name '*.olean*' ! -name '*.hash' \
  ! -name 'Main.*' ! -name 'MainCore.*' -print | LC_ALL=C sort | tar -cf - -T -) |
  tar -xf - -C "$root/.lake/build"
for tool in gmir-native mir mir-check mir-llc; do cp "$mir/$tool" "$root/.build/mir/"; done
cp "$filecheck" "$root/.build/llvm/out/bin/"

# The binaries contain code of LLVM, the Lean runtime and its libraries.
cp examples/LLVM-LICENSE.txt "$root/licenses/LLVM.txt"
prefix=$(lake env lean --print-prefix)
cp "$prefix/LICENSE" "$root/licenses/Lean.txt"
cp "$prefix/LICENSES" "$root/licenses/Lean-third-party.txt"

cat >"$root/PACKAGE" <<INFO
name: lean-gmir
version: $version
commit: $commit
source: https://github.com/lialan/lean-gmir/tree/$commit
llvm: $pin
lean: $(cat lean-toolchain)
platform: linux-x86_64
INFO

# Equal inputs give an equal archive.
tar --sort=name --owner=0 --group=0 --numeric-owner --mode=u+rw,go=rX \
  --mtime="@$(git show -s --format=%ct "$commit")" \
  -cf - -C "$stage" "$name" | gzip -n >"$out/$name.tar.gz.new"
mv "$out/$name.tar.gz.new" "$out/$name.tar.gz"
(cd "$out" && sha256sum "$name.tar.gz" >"$name.tar.gz.sha256")
echo "$out/$name.tar.gz"
