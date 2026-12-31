"""Nondeterministic values (C01): the Lean model.

`Lean` checks tests/RegionChoice.lean in the kernel.
"""
import unittest

import region_fixtures as fx
from lean_audit import AXIOMS, axiom_rows


class Lean(unittest.TestCase):
    """These tests run `lake env lean`, so they need the built library."""

    def test_theorems(self):
        output = fx.lean("tests/RegionChoice.lean")
        self.assertNotIn("sorry", output)
        audits = axiom_rows(output)
        self.assertGreaterEqual(len(audits), 20)
        for name, axioms in audits:
            self.assertLessEqual(axioms, AXIOMS, name)


if __name__ == "__main__":
    unittest.main()
