from pathlib import Path
import subprocess
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from logic_audit import audit, cohort


class LogicAudit(unittest.TestCase):
    def test_exact_domain(self):
        rows = cohort()
        self.assertEqual(len(rows), 29)
        self.assertEqual(len({r["id"] for r in rows}), 7)
        self.assertEqual(len({r["index"] for r in rows}), 29)

    def test_wrong_theorem(self):
        first, second, *_ = cohort()
        first["index"] = second["index"]
        with self.assertRaises(subprocess.CalledProcessError) as failure:
            audit([first])
        self.assertIn("type mismatch", failure.exception.output.lower())
