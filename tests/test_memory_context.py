"""Changed calculations that need a fact of their place, in functions with memory (28B10, 28A13.9, 28A14.9).

`Paths`, `Values` and `Kept` run the pairs of memory_context_cases.py through `gmir diff` and strict replay, and compare each
verdict with the interpreter of test_memory_forms.py. `Verifier` gives each production pair of the stage to MachineVerifier.
"""
import unittest

import form_cases
import historical_cases
import legal_mir
import memory_context_cases
import region_fixtures as fx
from test_memory_forms import FormPairs

CASES = memory_context_cases.build()


def select(*ids):
    names = [n for i in ids for n in memory_context_cases.ID[i]]
    return {n: c for n, c in CASES.items() if any(n.startswith(x[:-1]) for x in names)}


class ContextPairs(FormPairs):
    SELECT = staticmethod(select)


class Paths(ContextPairs, unittest.TestCase):
    """The condition of a branch is a premise on one path."""
    IDS = ("28B10.path",)


class Values(ContextPairs, unittest.TestCase):
    """The ranges of several loaded values in one statement."""
    IDS = ("28B10.value",)


class Kept(ContextPairs, unittest.TestCase):
    """A fact at a join, in a loop and after a store."""
    IDS = ("28B10.keep",)


class Verifier(unittest.TestCase):
    # Two memory operands: MachineVerifier rejects the instruction, and the pipeline gives no verdict (28B04.5).
    ILLEGAL = {("vector_gap_two", 0), ("vector_gap_two_new", 1)}

    def test_each_pair_belongs_to_a_class(self):
        self.assertEqual(set(select(*memory_context_cases.ID)), set(CASES))
        self.assertEqual({i for c in (Paths, Values, Kept) for i in c.IDS}, set(memory_context_cases.ID))

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_each_function_is_valid_mir(self):
        rows = {(n, s): c[s] for part in (form_cases.build(), CASES) for n, c in part.items() for s in (0, 1)}
        rows |= {(n, s): x for n, (_, *bodies) in historical_cases.CASES.items() for s, x in enumerate(bodies)}
        legal = form_cases.module({f"f{k}": x for k, (key, x) in enumerate(rows.items()) if key not in self.ILLEGAL})
        self.assertIsNone(legal_mir.errors(fx.LLC, legal))
        for key in sorted(self.ILLEGAL):
            found = legal_mir.errors(fx.LLC, form_cases.module({"f": rows[key]}))
            self.assertIn("must have one mem operand", found or "", key)
        self.assertEqual(legal_mir.unnoticed(fx.LLC), [])


if __name__ == "__main__":
    unittest.main()
