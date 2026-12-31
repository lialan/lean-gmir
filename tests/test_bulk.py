"""Copies, moves and fills of a fixed length in the function theorem (28D01 to 28D04).

The production classes run the pairs of bulk_cases.py through `gmir diff` and strict replay, and compare each verdict with
byte_model.py, which copies byte after byte and knows nothing of region_bulk.py.
"""
import unittest

# This import gives the path of the product modules.
from byte_model import ModelPairs, select
import bulk_cases
import memory_cases
import native_report
import region_fixtures as fx
import region_graph
import test_memory
import test_stores
from flag_cases import OPEN, PROVED, REFUTED

CASES = bulk_cases.build()


@fx.real_library_check
class Copies(ModelPairs, unittest.TestCase):
    """28D01: a copy between equal ranges or ranges without a common byte."""
    TABLE, IDS = bulk_cases, ("28D01",)

    def test_a_partly_undefined_source_has_no_verdict(self):
        """The program can make one part of the source poison. The model would make the complete destination poison."""
        # In `unsure_copy_other` the new side writes other bytes if the sum overflows. A search finds no proof there, and a
        # counterexample cannot read a poison byte. The answer still names the copy.
        for name in ("unsure_copy", "unsure_copy_other", "unsure_copy_lane", "unsure_copy_first_lane", "unsure_copy_loaded_lane",
                     "unsure_copy_loaded_first_lane", "copy_frame_undefined"):
            self.unsupported(name, self.rows[name])

    def test_a_limit_of_the_search_gives_no_verdict(self):
        """A store before the copy gives a part of its source. The pair is correct, and a proof here is progress and no error."""
        self.unsupported("copy_known_source", self.rows["copy_known_source"])

    def test_no_verdict_depends_on_equal_ranges_of_an_inline_copy(self):
        """Row bulk-copy-inline-equal of coverage.json. The other inline pairs have a verdict that is right for both readings."""
        for name in ("copy_inline_new", "copy_inline_equal"):
            self.unsupported(name, self.rows[name])
        self.reasons(dict(copy_inline_itself="unmodeled-bulk-operation"))
        # The changed byte must refute the copy even under the strict reading.
        inputs, _ = self.witness("copy_inline_byte")
        self.assertGreaterEqual(abs(inputs["$vgpr0_vgpr1"] - inputs["$vgpr2_vgpr3"]), 8)

    def test_the_other_bytes_are_the_difference(self):
        """First byte, last byte, length and the byte behind the range: the results are equal, and the memory is not."""
        for name in self.known("copy_first_byte", "copy_last_byte", "copy_short", "copy_behind", "copy_behind_written"):
            self.assertTrue(self.witness(name)[1]["probes"], name)
            # The search prefers an entry state in which both sides return, also if the source never touches the byte.
            self.assertEqual(self.rows[name]["function"]["ends"], dict(old="returns", new="returns"), name)

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_changed_test_is_rejected(self):
        """The two cases of the copy are a part of the evidence, and the kernel computes each one again."""
        def cases(d):
            return [b["cases"] for b in d["blocks"] if "cases" in b]

        def swap(d):
            for c in cases(d):
                c["same"], c["apart"] = c["apart"], c["same"]

        def length(d):
            # The step `distant` computes the length from the constants of the test.
            tests = [s["test"] for c in cases(d) for s in c["apart"]["chain"]["steps"] if "test" in s]
            self.assertTrue(tests)
            for x in tests:
                x["n"] += 1

        def unused(d):
            # The split itself does not need the length. The proof text in the evidence contains it.
            for c in cases(d):
                c["test"]["n"] += 1

        def known(d):
            # As if the ranges had no common byte without a test.
            for c in cases(d):
                c["same"] = c["apart"]
        for change in (swap, length, known):
            self.rejected("copy_two", "memory.json", change, "Lean rejected")
        self.rejected("copy_two", "memory.json", unused, "function.lean")

        def shorter(d):
            for x in d["instrs"]:
                x["opKey"] = x["opKey"].replace("(s64)", "(s56)")
        self.rejected("copy_two", "graph.old.json", shorter, "graph.")


@fx.real_library_check
class Moves(ModelPairs, unittest.TestCase):
    """28D02 and 28D03: a move permits each overlap."""
    TABLE, IDS = bulk_cases, ("28D02", "28D03")

    def test_the_counterexample_has_an_overlap(self):
        inputs, _ = self.witness("move_to_copy")
        distance = inputs["$vgpr0_vgpr1"] - inputs["$vgpr2_vgpr3"]
        self.assertTrue(0 < abs(distance) < 8, inputs)
        self.assertEqual(self.function("move_to_copy")["ends"], dict(old="returns", new="undefined"))
        # The opposite direction: this entry state is undefined for the source, so it is no counterexample.
        self.assertIn("copy_to_move", [*self.gaps, *(n for n, r in self.rows.items() if r["status"] == PROVED)])


@fx.real_library_check
class Fills(ModelPairs, unittest.TestCase):
    """28D04: a fill, its neighbors, the length 0, and the forms without a meaning here."""
    TABLE, IDS = bulk_cases, ("28D04",)

    def test_each_unknown_form_is_named(self):
        # Without `_deleted`, both functions are the same text, so there is no claim to refuse.
        self.reasons({f"unknown_{name}_deleted": reason for name, reason in dict(
            length="unmodeled-bulk-operation", size="unmodeled-bulk-operation", zero="unmodeled-bulk-operation", volatile="volatile-effect",
            fill_volatile="volatile-effect").items()})

    def test_the_length_zero_has_no_access(self):
        """A null pointer is no counterexample and gives no assumption: no instruction uses it."""
        self.assertNotEqual(self.rows["nothing_null_new"]["status"], REFUTED)
        self.assertEqual(self.function("nothing_read")["ends"], dict(old="returns", new="undefined"))
        # The search prefers an entry state in which both sides return. Then the copied byte is the difference.
        self.assertEqual(self.function("nothing_one")["ends"], dict(old="returns", new="returns"))
        self.assertTrue(self.witness("nothing_one")[1]["probes"])


class Reader(unittest.TestCase):
    """The importer. No Lean."""

    def keys(self, *text, name="f"):
        lines = bulk_cases.lines("\n".join(text), "%x", framed=any("%s" in x for x in text))
        texts = [memory_cases.module({name: lines})] * 2
        graph, = [test_memory.project(texts[0], name, "old", other=lambda: texts[1])[2]]
        return [x["opKey"].split(" [")[0] for x in graph.doc["instrs"]]

    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(select(bulk_cases, bulk_cases.ID)), set(CASES))
        self.assertEqual([*Copies.IDS, *Moves.IDS, *Fills.IDS], sorted(bulk_cases.ID))
        for i in bulk_cases.ID:
            self.assertLessEqual({PROVED, REFUTED}, {x[2] for x in select(bulk_cases, (i,)).values()}, i)


class Theorems(test_memory.Theorems):
    FILES = ("MemoryBulk", "MemoryBulkSpec", "MemoryOverlap", "MemoryChoice", "MemorySites", "MemoryUnread", "MemoryResize", "MemorySim",
             "MemoryWeave")


class Verifier(test_stores.Verifier):
    """MachineVerifier of the pin accepts both sides of each pair."""
    TABLE = bulk_cases


if __name__ == "__main__":
    unittest.main()
