#!/usr/bin/env bash
# The patched semantics invalidate the original catalog. Reprove in a copy
# so the independent Lean inventory continues to read the pinned inputs.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${LLVM_BUILD_DIR:?set LLVM_BUILD_DIR to the pinned LLVM build}"
export GIRS_LLVM_BUILD="$(realpath "$LLVM_BUILD_DIR")"
export GIRS_PLUGIN_BUILD="$PWD/.build/plugin"
export GIRS_LLC="$GIRS_PLUGIN_BUILD/bin/llc"
test -x "$GIRS_LLC"
export PYTHONDONTWRITEBYTECODE=1 GIRS_DIFFERENTIAL=1
work=$(mktemp -d "$PWD/.build/regression-XXXXXX")
trap 'rm -rf "$work"' EXIT
git -c advice.detachedHead=false clone -q .consumer "$work"
for patch in "$PWD"/integration/*.patch; do
  git -C "$work" apply "$patch"
done
cd "$work/tools/gisel-rule-synth"
python3 gi-rule-synth.py refresh-known --timeout-ms 60000
# Recreate the historical profiles solely for the isolated regression suite.
python3 - <<'PYTHON'
from pathlib import Path
from girs import emit, known, targets

db = known.load("rules.json")
for name, old in emit.load_profiles().items():
    new = known.pin(db, old, targets.get(name))
    for k in ("order", "revisions"):
        if new["baseline"][k] != old["baseline"][k]:
            raise ValueError(f"changed {name} {k}")
    known.write(new, Path("targets") / (name + ".json"))
PYTHON
python3 gi-rule-synth.py emit --check
python3 -m unittest discover -s tests -v
