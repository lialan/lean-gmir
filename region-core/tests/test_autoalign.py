"""RD04 without hints: the alignment search goes from 1:1 to 2:1 by itself, and Lean decides.

The caller gives two abstract programs and nothing else: no cut, no phase,
no hit count and no invariant. Tests marked `lean` run `lake env lean`.
"""
import unittest

from test_relfind import PH_NEW, PH_OLD, ROOT, lean
from region_core.discovery import autoalign, relfind as rf


def masked(text):
    """The loop of the plan: the accumulator takes `k & 15`."""
    return text.replace("a = add a, k", "m = and k, 15\n  a = add a, m")


class Search(unittest.TestCase):
    @lean
    def test_lean_checks_the_found_alignment(self):
        for name, wrap in (("plain", str), ("masked", masked)):
            with self.subTest(name):
                result = autoalign.solve(wrap(PH_OLD), wrap(PH_NEW), total=True, root=ROOT)
                self.assertEqual(result["status"], "CHECKED")
                last = result["rounds"][-1]
                self.assertEqual((last["proposal"], last["lean"]["ok"], last["reusedLocalProofs"]), ("stop-2", True, []))
                text, count = rf.lean_file([("Auto", result["solution"])])
                self.assertGreaterEqual(count, 2)
                self.assertIn("FunctionTotal", text)
                self.assertNotIn("sorry", text)

if __name__ == "__main__":
    unittest.main()
