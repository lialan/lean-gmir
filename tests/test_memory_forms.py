"""Indexed loads, vector loads, joins and control flow in the function theorem (28B09, 28B10, 28A13 to 28A15).

The production classes run the pairs of form_cases.py through `gmir diff` and strict replay.
"""
import unittest
from unittest.mock import patch

import form_cases
import region_fixtures as fx
import test_loads
import test_memory

CASES = form_cases.build()


def select(*ids):
    names = [n for i in ids for n in form_cases.ID[i]]
    return {n: c for n, c in CASES.items() if any(n == x or x[-1] == "*" and n.startswith(x[:-1]) for x in names)}


@fx.real_library_check
class FormPairs(test_loads.LoadPairs):
    """`IDS` selects the pairs of one class."""
    SELECT = staticmethod(select)
    MODULE = staticmethod(form_cases.module)

    @classmethod
    def setUpClass(cls):
        with patch.object(test_loads, "select", cls.SELECT):
            super().setUpClass()


class Indexed(FormPairs, unittest.TestCase):
    """28B09, and the indexed loads of 28A13 to 28A15."""
    IDS = ("28B09",)

    def test_the_address_decides_a_refutation(self):
        """28B09: the two sides load the same value. Only the returned address is different."""
        for name in self.known("index_address", "index_address_old"):
            self.assertEqual(self.rows[name]["function"]["ends"], dict(old="returns", new="returns"), name)
            old, new = self.rows[name]["witness"][1]
            self.assertEqual(sum(x != y for x, y in zip(old, new, strict=True)), 1, name)

    def test_the_two_addresses_hold_different_values(self):
        """28B09: the counterexample of `index_value_only` has other bytes at p and at p + 4."""
        inputs, memory = self.witness("index_value_only")
        base = inputs["$vgpr0_vgpr1"]
        cells = {(s, a): v for s, a, v in memory["cells"]}
        self.assertNotEqual(*([cells.get((0, base + at + k), 0) for k in range(4)] for at in (0, 4)))

    def test_the_reasons(self):
        self.reasons(dict(index_volatile="volatile-effect"))


class Vectors(FormPairs, unittest.TestCase):
    """The vector loads of 28A13 to 28A15 and narrowing of non-power-of-two byte counts."""
    IDS = ("28A13.vector", "28A14.vector", "28B04.odd")
    # MachineVerifier rejects a load with two memory operands.
    ILLEGAL = ("vector_gap_two", "vector_gap_two_new")
    REASON = dict(volatile="volatile-effect", atomic="atomic-effect", two="multiple-memory-operands",
                  invariant="unmodeled-memory-attribute")

    def test_each_gap_has_a_name(self):
        self.reasons({f"vector_gap_{n}{s}": r for n, r in self.REASON.items() for s in ("", "_new")})
        for name in self.rows:
            if name.startswith("vector_gap_") and not name.startswith("vector_gap_odd_"):
                self.unsupported(name, self.rows[name])

    def test_the_complete_range_is_the_reason(self):
        for name in self.known("vector_new_range_short", "vector_unused_new", "vector_lane_alignment"):
            self.assertEqual(self.rows[name]["function"]["ends"], dict(old="returns", new="undefined"), name)
        inputs, memory = self.witness("vector_new_range_short")
        base = inputs["$vgpr0_vgpr1"]
        _, rights = test_memory.memory_bytes(memory)
        self.assertEqual({k for k in range(8) if (0, base + k) in rights} & {0, 1, 2, 3}, {0, 1, 2, 3})
        self.assertFalse({(0, base + k) for k in range(8)} <= rights.keys())


class Joins(FormPairs, unittest.TestCase):
    """28B11 and 28B12: a fact about a value of two loads."""
    IDS = ("28B11.joins", "28B12.joins")


class Flow(FormPairs, unittest.TestCase):
    """28B10: loads on one path, facts over edges and in loops."""
    IDS = ("28B10",)

    def test_an_unsafe_path_is_the_reason(self):
        for name in self.known("guard_hoisted", "guard_other_path"):
            self.assertEqual(self.rows[name]["function"]["ends"], dict(old="returns", new="undefined"), name)


class Reader(unittest.TestCase):
    """The importer. No Lean."""

    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(select(*form_cases.ID)), set(CASES))
        self.assertEqual({i for c in (Indexed, Vectors, Joins, Flow) for i in c.IDS}, set(form_cases.ID))


class Theorems(test_memory.Theorems):
    FILES = ("MemoryMerge", "MemoryFlow", "MemoryContext", "MemoryForms", "MemorySim", "MemoryLoad")


if __name__ == "__main__":
    unittest.main()
