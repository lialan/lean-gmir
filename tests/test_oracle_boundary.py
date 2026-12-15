"""Legacy clients must not load a solver accidentally, even if installed."""
import os
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / ".consumer/tools"


class OracleBoundary(unittest.TestCase):
    def test_disabled_by_default(self):
        probe = """
import runpy, sys

class Trap:
    def find_spec(self, name, *args):
        if name == 'z3':
            raise AssertionError('unexpected solver import')

sys.meta_path.insert(0, Trap())
sys.path.insert(0, 'gisel-rule-synth')
from girs import history, opcheck, smt
for module in (history, opcheck, smt):
    try:
        module.z3.Solver()
    except RuntimeError as e:
        assert 'differential' in str(e), e
    else:
        raise AssertionError(module)
runpy.run_path('gisel-rule-synth/eval_parallel.py')
try:
    runpy.run_path('gisel-egraph/verify_rules.py')
except SystemExit as e:
    assert 'differential' in str(e), e
else:
    raise AssertionError('legacy e-graph verifier enabled')
"""
        env = os.environ.copy()
        env.pop("GIRS_DIFFERENTIAL", None)
        subprocess.run([sys.executable, "-I", "-S", "-c", probe], cwd=TOOLS,
                       env=env, check=True, timeout=15)

    def test_comparison_scripts_require_opt_in(self):
        env = os.environ.copy()
        env.pop("GIRS_DIFFERENTIAL", None)
        for script, args in [("freeze", []), ("paired", []), ("fold_oracle", []),
                             ("catalog_timing", ["oracle", "joint"])]:
            with self.subTest(script=script):
                proc = subprocess.run(
                    [sys.executable, "-S", f"integration/{script}.py", *args],
                    cwd=ROOT, env=env, capture_output=True, text=True, timeout=15)
                self.assertNotEqual(proc.returncode, 0)
                self.assertIn("disabled outside differential tests", proc.stderr)
