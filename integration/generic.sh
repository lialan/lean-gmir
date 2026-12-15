#!/usr/bin/env bash
# No consumer checkout, LLVM build, third-party Python modules or target plugin.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
rm -f .build/generic.json
unset PYTHONPATH PYTHONHOME
export PYTHONDONTWRITEBYTECODE=1
lake build
lake env lean tests/TrustProbe.lean
for suite in generic worker queries lanes recipes projections; do
  python3 -S -m unittest discover -s tests -p "test_$suite.py"
done
python3 -S integration/generic.py
