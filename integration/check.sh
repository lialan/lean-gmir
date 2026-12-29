#!/usr/bin/env bash
# The research workflow uses Lean, Git, Python's standard library and the built plugin.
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
rm -f .build/results.json .build/ledger.json
bash integration/setup.sh --check
unset PYTHONPATH PYTHONHOME GIRS_DIFFERENTIAL GMIR_TEST_LIBRARY_CACHE GMIR_TEST_LIBRARY_CACHE_REPLAY
# This suite audits the Python interpreter and its certificate format.
export GMIR_MIR_ENGINE=paired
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
  predicates
  behavior
  setup
  access
  oracle_boundary
  generic
  logic_audit
  ordinary_check
  joint_check
  worker
  history
  queries
  fact_implication
  synthesis
  dominance
  inventory
  recheck
  clients
  discovery
  roundtrips
  pilot
  egraph
  fold_regions
  opcheck
  amdgcn
  lanes
  vectors
  siblings
  recipes
  projections
  results
  compare
  mibench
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
python3 -S integration/logic_audit.py
python3 -S integration/replay.py
tool=.consumer/tools/gisel-rule-synth
python3 -S "$tool/gi-rule-synth.py" refresh-known --lean
python3 -S integration/clients.py
python3 -S integration/history.py
python3 -S integration/fact_implication.py
python3 -S integration/synthesis.py
python3 -S integration/candidates.py
python3 -S "$tool/gi-rule-synth.py" recheck --lean
python3 -S "$tool/gi-rule-synth.py" emit --lean-check
for db in rules candidates; do
  python3 -S "$tool/gi-rule-synth.py" joint-recheck --lean --rules "$tool/joint/$db.json"
done
python3 -S "$tool/gi-rule-synth.py" joint-emit --lean-check --rules "$tool/joint/rules.json"
if [[ ${1:-} == --core ]]; then exit 0; fi
: "${LLVM_BUILD_DIR:?set LLVM_BUILD_DIR and run integration/build.sh first}"
python3 -S integration/discover.py
python3 -S integration/pilot.py
python3 -S "$tool/eval_parallel.py" --lean-pilot
python3 -S integration/instances.py
python3 -S integration/choices.py
python3 -S -m unittest discover -s tests -p test_choice_windows.py
python3 -S -m unittest discover -s tests -p test_borrow.py
python3 -S -m unittest discover -s tests -p test_readback.py
python3 -S integration/borrow.py
python3 -S "$tool/eval_fp_conversions.py" --lean-roundtrips
python3 -S integration/codegen.py
python3 -S .consumer/tools/gisel-egraph/verify_rules.py --lean-subset
python3 -S integration/materialize.py
python3 -S integration/fold_regions.py
python3 -S integration/results.py
python3 -S integration/ledger.py
