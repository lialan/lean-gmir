"""The summary of the memory effects of a region (28C14 and 28C15).

Lean computes the summary from the program (`MemoryProgram.summary` in GMIR/MemorySummary.lean). `memory.json` stores it, and
strict replay compares it. The production classes run the pairs of summary_cases.py through `gmir diff` and strict replay.
"""
import unittest

import region_fixtures as fx
import summary_cases
import test_stores
from flag_cases import PROVED, REFUTED
import test_memory
from test_memory import chosen, TablePairs

CASES = summary_cases.build()


class SummaryPairs(TablePairs):
    TABLE = summary_cases


@fx.real_library_check
class Regions(SummaryPairs, unittest.TestCase):
    """28C14: a proof uses the summary in place of the instructions of a region."""
    IDS = ("28C14",)


@fx.real_library_check
class Order(SummaryPairs, unittest.TestCase):
    """28C15: the summary keeps the order, the conditions and the dependencies. This is evidence about the representation. It
    says nothing about another wave or agent."""
    IDS = ("28C15",)


class Table(unittest.TestCase):
    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(chosen(summary_cases, summary_cases.ID)), set(CASES))
        self.assertEqual({*Regions.IDS, *Order.IDS}, set(summary_cases.ID))


class Verifier(test_stores.Verifier):
    TABLE = summary_cases


class Theorems(test_memory.Theorems):
    FILES = ("MemorySummary", "MemoryResize", "MemoryFlow", "MemorySim")

    def test_the_model_agrees_with_the_table(self):
        self.assertEqual({PROVED, REFUTED}, {x[2] for x in CASES.values()})


if __name__ == "__main__":
    unittest.main()
