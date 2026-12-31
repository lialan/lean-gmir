"""Shifts and their flags in the function theorem (I02): acceptance cases B09 to B14.

`Meaning` checks the theorems of tests/RegionShifts.lean. `Production` runs the pairs of shift_cases.py through
`gmir diff` and strict replay.
"""
import re
import unittest

import legal_pairs
import region_fixtures as fx
import shift_cases
import test_flags
SOURCE = (fx.ROOT / "tests/RegionShifts.lean").read_text()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class Meaning(test_flags.Comparison, unittest.TestCase):
    def test_the_theorems(self):
        """Lean accepts tests/RegionShifts.lean, and its theorems use the standard axioms only."""
        self.assertIsNone(re.search(r"\b(sorry|admit|native_decide|axiom)\b", SOURCE.replace("#print axioms", "")))
        output = "\n".join(self.lean(SOURCE.replace("import GMIR\n", "", 1)))
        named = re.findall(r"^#print axioms (\S+)$", SOURCE, re.M)
        self.assertGreater(len(named), 10)
        for name in named:
            found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output)
            self.assertTrue(found, name)
            self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, AXIOMS, name)


@fx.real_library_check
class Production(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    CASES = shift_cases
    SHARDS = 16

    def test_the_counterexamples_are_at_the_limit(self):
        """B09 and B11: the input of the theorem has a large amount, or it breaks the condition of the flag."""
        for op in ("shl", "lshr", "ashr"):
            for name in self.known(f"{op}_masked_amount_back", f"{op}_large_is_zero_back"):
                with self.subTest(name):
                    self.assertGreaterEqual(self.rows[name]["function"]["inputs"]["$vgpr1"], 32)
        for op in ("lshr", "ashr"):
            given = self.inputs(f"{op}_exact_add")
            self.assertLess(given["$vgpr1"], 32)
            self.assertTrue(given["$vgpr0"] % 2 ** given["$vgpr1"])

if __name__ == "__main__":
    unittest.main()
