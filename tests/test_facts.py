"""Contextual facts in the function theorem (A01): acceptance cases 27A01 to 27A10.

Run one class alone, for example `python3 -B -S -m unittest test_facts.Meaning`: only `Production` runs `gmir`.

`Meaning` makes Lean check tests/RegionFacts.lean. `Production` runs the
pairs through `gmir diff` and strict replay.
"""
import re
import unittest

import fact_cases
import legal_mir
import region_fixtures as fx
import test_flags
from test_control import AXIOMS


class Meaning(test_flags.Comparison, unittest.TestCase):
    def test_the_theorems(self):
        """Lean accepts tests/RegionFacts.lean, and its theorems use the standard axioms only."""
        source = (fx.ROOT / "tests/RegionFacts.lean").read_text()
        output = "\n".join(self.lean(source.replace("import GMIR\n", "", 1)))
        named = re.findall(r"^#print axioms (\S+)$", source, re.M)
        self.assertEqual(len(named), 21)
        for name in named:
            found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output)
            self.assertTrue(found, name)
            self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, AXIOMS, name)


@fx.real_library_check
class Production(test_flags.Pairs, unittest.TestCase):
    CASES = fact_cases
    MODULE = staticmethod(legal_mir.module)
    # Each shard is two processes, and each process rechecks the library in the kernel once.
    SHARDS = 4
    UNDECIDED = (*test_flags.Pairs.UNDECIDED, "REGIONS_REFUTED")

if __name__ == "__main__":
    unittest.main()
