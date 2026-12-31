"""Nondeterministic values (C01): the Lean model.

`Lean` checks tests/RegionChoice.lean in the kernel.
"""
import re
import unittest

import region_fixtures as fx
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class Lean(unittest.TestCase):
    """These tests run `lake env lean`, so they need the built library."""

    def test_theorems(self):
        output = fx.lean("tests/RegionChoice.lean")
        self.assertNotIn("sorry", output)
        audits = re.findall(r"'([\w.']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
        self.assertGreaterEqual(len(audits), 20)
        for name, axioms in audits:
            self.assertLessEqual({a.strip() for a in axioms.split(",") if a.strip()}, AXIOMS, name)


if __name__ == "__main__":
    unittest.main()
