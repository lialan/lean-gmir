from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from recheck import TOOL, recheck
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


class Recheck(unittest.TestCase):
    def test_fixed_compiler_inputs(self):
        verifier = TOOL.parent / "gisel-egraph/verify_rules.py"
        for args in ([TOOL / "eval_fp_conversions.py", "--lean-roundtrips", "--jobs", "1"],
                     [TOOL / "eval_parallel.py", "--lean-pilot", "--jobs", "1"],
                     [verifier, "--lean-subset", "--dump", "other"]):
            p = subprocess.run([sys.executable, "-S", *args], capture_output=True,
                               text=True, timeout=10)
            self.assertNotEqual(p.returncode, 0)
            self.assertIn("without other options", p.stderr)

    def test_no_sample_option(self):
        """The option that compared Lean with sampled inputs does not exist, alone or with other options."""
        cli = TOOL / "gi-rule-synth.py"
        for more in ([], ["--update"], ["--seed", "0"]):
            p = subprocess.run([sys.executable, "-S", cli, "check-ops", "--lean-samples", *more],
                               capture_output=True, text=True, timeout=10)
            self.assertNotEqual(p.returncode, 0)
            self.assertIn("unrecognized arguments: --lean-samples", p.stderr)

    def test_wrong_database(self):
        cli = TOOL / "gi-rule-synth.py"
        for args in (["recheck", TOOL / "joint/rules.json"],
                     ["joint-recheck", "--rules", TOOL / "rules.json"]):
            p = subprocess.run([sys.executable, "-S", cli, *args, "--lean"],
                               capture_output=True, text=True, timeout=10)
            self.assertNotEqual(p.returncode, 0)
            self.assertIn("unsupported catalog for Lean replay", p.stderr)

    @real_library_check
    @patch("recheck.candidates")
    @patch("recheck.inventory")
    def test_replay_only(self, inventory, candidates):
        path = TOOL / "joint/candidates.json"
        candidates.side_effect = ValueError("corrupt proof")
        with self.assertRaisesRegex(ValueError, "corrupt proof"):
            recheck("joint-recheck", path)
        inventory.assert_called_once_with(check=True)
        candidates.assert_called_once_with(recheck=True)
        inventory.side_effect = ValueError("missing mapping")
        with self.assertRaisesRegex(ValueError, "missing mapping"):
            recheck("joint-recheck", path)
        candidates.assert_called_once()
