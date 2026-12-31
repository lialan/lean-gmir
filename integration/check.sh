#!/usr/bin/env bash
# The local gate: the source audit, the Lean checks and the test suites. It needs Lean, Git and Python's standard library.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -S - <<'PYTHON'
import json
from pathlib import Path
from integration.worker import require, toolchain

toolchain()
require(Path("lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0", "Lean pin")
manifest = json.loads(Path("lake-manifest.json").read_text())
require(manifest["name"].strip("«»") == "lean-gmir" and manifest["packages"] == [], "Lake manifest")
PYTHON
mkdir -p .build
unset PYTHONPATH PYTHONHOME GIRS_DIFFERENTIAL GMIR_TEST_LIBRARY_CACHE GMIR_TEST_LIBRARY_CACHE_REPLAY
export PYTHONDONTWRITEBYTECODE=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
python3 -S - <<'PY'
from importlib.util import find_spec
from shutil import which
if find_spec("z3") or which("z3"):
    raise SystemExit("run with the optional solver off the module and executable paths")
PY
lake build
python3.13 -B -S tests/no_fuzzing.py
lake env lean tests/TrustProbe.lean
bash integration/reflection.sh
lake env lean integration/Context.lean
lake env lean integration/VectorIndex.lean
lake env lean integration/Intrinsic.lean
lake env lean tests/RegionComposition.lean
lake env lean tests/RegionLoop.lean
lake env lean tests/RegionRelation.lean
lake env lean tests/RegionMutableSlots.lean
lake env lean tests/RegionTotal.lean
lake env lean tests/RegionDiscovery.lean
lake env lean tests/RegionDiscoveryGiven.lean
lake env lean tests/RegionGaps.lean
lake env lean tests/RegionRelabel.lean
# One suite in each line. The tests of an instruction family are not here: integration/families/ declares them.
suites=(
  no_fuzzing
  behavior
  generic
  worker
  queries
  opcheck
  amdgcn
  region_baseline
  region_alignment
  region_capture
  region_mutants
  region_replay
  region_repairs
  region_compose
  region_loop_mutants
  region_chunks
  region_incremental
  region_core_exe
  region_realign
  region_hardening
  region_discovery
  region_isolated_core
  region_handover
  region_lean_binding
  region_choice
  region_report
  regions
  pipeline
  cli_automatic
  families
)
declared=$(PYTHONPATH=integration python3 -S -c 'import families; print(*families.tests(), sep="\n")')
for name in $declared; do
  case $name in
    *.lean) lake env lean "$name" ;;
    *) [[ " ${suites[*]} " == *" ${name#test_} "* ]] || suites+=("${name#test_}") ;;
  esac
done
for suite in "${suites[@]}"; do
  python3 -S -m unittest discover -s tests -p "test_$suite.py"
done
lake env leanchecker RegionCore
python3 -S -m unittest discover -s region-core/tests -p 'test_*.py'
