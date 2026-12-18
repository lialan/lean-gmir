#!/usr/bin/env bash
# Run outside the production Lake package, with an immutable GMIR pin for this checkout.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
unset ELAN_TOOLCHAIN LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
py=python3
if ! "$py" -c 'import tomllib' 2>/dev/null; then py=python3.11; fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
mkdir -p .build
case "${1:---clean}" in
  --clean) run=$(mktemp -d "$root/.build/clean-XXXXXXXX") ;;
  --warm) run=$root/.build/warm; mkdir -p "$run" ;;
  *) echo 'Usage: scripts/check.sh [--clean|--warm]' >&2; exit 2 ;;
esac
echo "Workspace and logs: $run"
cp lean-toolchain UnifiedSmoke.lean NativeSmoke.lean "$run/"
# The checked-in lock records the acceptance baseline. A commit cannot contain
# its own hash, so only the disposable copies get the enclosing commit's SHA.
baseline=$("$py" -c 'import json
pkgs = json.load(open("lake-manifest.json"))["packages"]
pin, = [p["rev"] for p in pkgs if p["name"].strip("«»") == "lean-gmir"]
print(pin)')
[[ $baseline =~ ^[0-9a-f]{40}$ ]]
head=$(git rev-parse HEAD)
for file in lakefile.toml lake-manifest.json; do
  sed "s/$baseline/$head/g" "$file" > "$run/$file"
done
cd "$run"
cp lake-manifest.json expected.json
measure() {
  local name=$1
  shift
  systemd-run --user --scope -q "$py" "$root/scripts/measure.py" "$run/$name" "$@" ||
    { tail -40 "$name.log"; return 1; }
}
# Resolve public SSH URLs over HTTPS without modifying persistent Git settings.
(
  export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=url.https://github.com/.insteadOf GIT_CONFIG_VALUE_0=git@github.com:
  measure resolve lake env lean --version
)
cmp lake-manifest.json expected.json
test "$(git -C .lake/packages/lean-gmir rev-parse HEAD)" = "$head"
measure pins "$py" "$root/scripts/audit.py" --latest
if [[ ${1:---clean} == --clean ]]; then
  for dep in . .lake/packages/*; do test ! -e "$dep/.lake/build"; done
  measure cold lake build
fi
measure warm lake build
measure smoke lake env lean UnifiedSmoke.lean
measure trust "$py" "$root/scripts/trust.py" "$run/smoke.log"
measure kernel lake env leanchecker --verbose UnifiedSmoke
measure link lake build nativeSmoke
measure native .lake/build/bin/nativeSmoke
measure verified "$py" "$root/scripts/audit.py" --latest --built
cmp lake-manifest.json expected.json
echo "Smoke, trust, kernel, linkage and dependency checks passed. Logs in $run"
