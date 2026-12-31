"""The summary of the memory effects of a region (28C14 and 28C15).

Lean computes the summary from the program (`MemoryProgram.summary` in GMIR/MemorySummary.lean). `memory.json` stores it, and
strict replay compares it. The production classes run the pairs of summary_cases.py through `gmir diff` and strict replay,
and compare each verdict with byte_model.py.
"""
import json
import unittest

# This import gives the path of the product modules.
from byte_model import run, ModelPairs, select
import region_fixtures as fx
import summary_cases
import test_memory
import test_stores
from flag_cases import PROVED, REFUTED

CASES = summary_cases.build()


class SummaryPairs(ModelPairs):
    TABLE = summary_cases

    def summary(self, name, side="old"):
        """[(accesses, edges)] for each region."""
        doc = json.loads((self.evidence(name) / "memory.json").read_bytes())
        return [(b["accesses"], b["edges"]) for b in doc["summary"][side]]

    def output(self, name, region, reg):
        """What the summary says about a register at the end of a region."""
        doc = json.loads((self.evidence(name) / "memory.json").read_bytes())
        row, = (x for x in doc["summary"]["old"][region]["outputs"] if x["reg"] == reg)
        return row

    def changed(self, name, change):
        self.rejected(name, "memory.json", lambda d: change(d["summary"]["old"]), "different summary")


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
        self.assertEqual(set(select(summary_cases, summary_cases.ID)), set(CASES))
        self.assertEqual({*Regions.IDS, *Order.IDS}, set(summary_cases.ID))

    def test_read_after_write_on_alias(self):
        old, new, expected = CASES["order_write_read_swapped"]
        self.assertEqual(expected, REFUTED)
        self.assertEqual([run(x, test_memory.State(*test_memory.word_state()))[0] for x in (old, new)], [7, 0x04030201])


class Verifier(test_stores.Verifier):
    TABLE = summary_cases


class Theorems(test_memory.Theorems):
    FILES = ("MemorySummary", "MemoryResize", "MemoryFlow", "MemorySim")

    def test_the_model_agrees_with_the_table(self):
        self.assertEqual({PROVED, REFUTED}, {x[2] for x in CASES.values()})


if __name__ == "__main__":
    unittest.main()
