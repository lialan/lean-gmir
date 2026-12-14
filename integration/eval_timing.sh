#!/usr/bin/env bash
# Optional differential benchmark. Use the oracle environment.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
lake build gmir GMIR:static
lake env lean -c .build/eval.c integration/EvalTiming.lean
lake env leanc -O3 -o .build/eval .build/eval.c \
  .lake/build/ir/GMIR/Decode.c.o.export .lake/build/lib/liblean_x2dgmlir_GMIR.a
python3 integration/eval_timing.py
