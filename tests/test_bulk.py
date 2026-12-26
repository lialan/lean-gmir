"""Copies, moves and fills of a fixed length in the function theorem (28D01 to 28D04).

The production classes run the pairs of bulk_cases.py through `gmir diff` and strict replay, and compare each verdict with
byte_model.py, which copies byte after byte and knows nothing of region_bulk.py. In `Kernel` one rule of the search is wrong,
and Lean refuses each proposal.
"""
import unittest

# This import gives the path of the product modules.
from byte_model import ModelPairs, WrongSearch, select
import bulk_cases
import memory_cases
import region_bulk
import region_bulk_search
import region_fixtures as fx
import region_graph
import region_memory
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
            row = self.all[1][name]
            self.assertEqual(row["status"], "UNSUPPORTED", (name, row))
            self.assertRegex((row.get("function") or {}).get("reason") or row["reason"], "partly-undefined-copy|uninitialized-memory")

    def test_a_limit_of_the_search_gives_no_verdict(self):
        """A store before the copy gives a part of its source. The pair is correct, and a proof here is progress and no error."""
        self.assertEqual(self.all[1]["copy_known_source"]["status"], "UNKNOWN")

    def test_no_verdict_depends_on_equal_ranges_of_an_inline_copy(self):
        """Row bulk-copy-inline-equal of coverage.json. The other inline pairs have a verdict that is right for both readings."""
        for name in ("copy_inline_new", "copy_inline_equal"):
            self.assertEqual(self.all[1][name]["status"], "UNKNOWN", name)
        self.reasons(dict(copy_inline_itself="unmodeled-bulk-operation"))
        # The changed byte must refute the copy even under the strict reading.
        inputs, _ = self.witness("copy_inline_byte")
        self.assertGreaterEqual(abs(inputs["$vgpr0_vgpr1"] - inputs["$vgpr2_vgpr3"]), 8)

    def test_the_other_bytes_are_the_difference(self):
        """First byte, last byte, length and the byte behind the range: the results are equal, and the memory is not."""
        for name in ("copy_first_byte", "copy_last_byte", "copy_short", "copy_behind", "copy_behind_written"):
            self.assertTrue(self.witness(name)[1]["probes"], name)
            # The search prefers an entry state in which both sides return, also if the source never touches the byte.
            self.assertEqual(self.rows[name]["function"]["ends"], dict(old="returns", new="returns"), name)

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
        self.assertEqual(self.rows["move_to_copy"]["function"]["ends"], dict(old="returns", new="undefined"))
        # The opposite direction: this entry state is undefined for the source, so it is no counterexample.
        self.assertEqual(self.rows["copy_to_move"]["status"], PROVED)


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
        self.assertEqual(self.rows["nothing_null_new"]["status"], PROVED)
        self.assertEqual(self.rows["nothing_read"]["function"]["ends"], dict(old="returns", new="undefined"))
        # The search prefers an entry state in which both sides return. Then the copied byte is the difference.
        self.assertEqual(self.rows["nothing_one"]["function"]["ends"], dict(old="returns", new="returns"))
        self.assertTrue(self.witness("nothing_one")[1]["probes"])


class Reader(unittest.TestCase):
    """The importer. No Lean."""

    def keys(self, *text, name="f"):
        lines = bulk_cases.lines("\n".join(text), "%x", framed=any("%s" in x for x in text))
        texts = [memory_cases.module({name: lines})] * 2
        graph, = [test_memory.project(texts[0], name, "old", other=lambda: texts[1])[2]]
        return [x["opKey"].split(" [")[0] for x in graph.doc["instrs"]]

    def test_only_a_copy_with_unknown_ranges_has_a_test(self):
        def tests(*text):
            return sum(k == "G_UDIV" for k in self.keys(*text))
        self.assertEqual(tests("copy 8 %p, %q"), 1)
        for text in (["move 8 %p, %q"], ["copy 8 %l, %q"], ["copy 8 %p, %p"], ["%a = %p + 8", "copy 8 %a, %p"], ["copy 8 %s, %q"]):
            self.assertEqual(tests(*text), 0, text)
        # A partial overlap is known, and the copy keeps its test. The test is false for each address.
        self.assertEqual(tests("%a = %p + 4", "copy 8 %a, %p"), 1)

    def test_the_alignment_and_the_space_come_from_the_operands(self):
        keys = self.keys("copy 8 %l, %q, align 4 2")
        self.assertIn("G_LOAD :: (load (s64), align 2, addrspace 1)", keys)
        self.assertIn("G_STORE :: (store (s64), align 4, addrspace 3)", keys)

    def test_a_poison_lane_makes_the_copy_partly_undefined(self):
        """Each lane of a vector store and of a vector load counts, and not only the first one."""
        for name, expected in dict(unsure_copy=True, unsure_copy_lane=True, unsure_copy_first_lane=True, unsure_copy_loaded_lane=True,
                                   unsure_copy_loaded_first_lane=True, sure_copy=False).items():
            texts = [memory_cases.module({name: lines}) for lines in CASES[name][:2]]
            doc = test_memory.project(texts[0], name, "old", other=lambda: texts[1])[2].doc
            self.assertEqual(bool(region_bulk.partly_undefined(doc, region_memory.effects(doc))), expected, name)

    def test_the_length_zero_leaves_no_instruction(self):
        self.assertFalse([k for k in self.keys("copy 0 %p, %q") if "::" in k])

    def test_an_unknown_part_keeps_the_operation(self):
        """The operation stays in the graph as an effect without a model. It is never dropped."""
        ends = ":: (store (s8), addrspace 1), (load (s8), addrspace 1)"
        size = "%n1:_(i64) = G_CONSTANT i64 8"
        for text in (f"G_MEMCPY %p(p1), %q(p1), %n1(i64), 0 {ends.replace('store ', 'volatile store ')}",
                     "G_MEMCPY %p(p1), %q(p1), %n1(i64), 0 :: (store (s8), addrspace 1)",
                     f"G_MEMCPY %p(p1), %q(p1), %n1(i64), 0 {ends.replace('(load (s8)', '(load (s8), align 3')}",
                     f"G_MEMCPY %p(p1), %q(p1), %n1(i64), 0 {ends.replace('(load (s8), addrspace 1)', '(load (s8))')}",
                     f"G_MEMCPY %p(p1), %q(p1), %n1(i64), 0 {ends.replace('(s8)', '(s32)')}",
                     "G_MEMCPY %p(p1), %q(p1), %n1(i64), 0"):
            keys = self.keys(size, text)
            self.assertEqual(sum(k.startswith("G_MEMCPY") for k in keys), 1, (text, keys))
        self.assertFalse(any(k.startswith("G_MEMCPY") for k in self.keys(size, f"G_MEMCPY %p(p1), %q(p1), %n1(i64), 0 {ends}")))

    def test_a_masked_frame_address_has_an_unknown_distance(self):
        """The mask can move the address, so a copy between two parts of the object stays an operation without a model."""
        keys = self.keys("%k:_(i32) = G_CONSTANT i32 -8", "%a = %s + 4", "%m:_(p5) = G_PTRMASK %a, %k(i32)", "copy 4 %m, %s")
        self.assertEqual(sum(k.startswith("G_MEMCPY") for k in keys), 1, keys)
        self.assertFalse(any(k.startswith("G_MEMCPY") for k in self.keys("%a = %s + 4", "copy 4 %a, %s")))

    def test_a_frame_address_that_leaves_has_no_model(self):
        """Then another pointer can reach the object, and the copy has no test for it."""
        for text in (["%k:_(i32) = G_CONSTANT i32 -8", "%m:_(p5) = G_PTRMASK %s, %k(i32)", "copy 4 %p, %m"],
                     ["G_STORE %s(p5), %p(p1) :: (store (p5), addrspace 1)", "copy 4 %q, %s"]):
            lines = bulk_cases.lines("\n".join(text), "%x", framed=True)
            texts = [memory_cases.module(dict(f=lines))] * 2
            doc = test_memory.project(texts[0], "f", "old", other=lambda: texts[1])[2].doc
            self.assertRegex(region_memory.gap(doc, doc, ()), "escaped-object", text)

    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(select(bulk_cases, bulk_cases.ID)), set(CASES))
        self.assertEqual([*Copies.IDS, *Moves.IDS, *Fills.IDS], sorted(bulk_cases.ID))
        for i in bulk_cases.ID:
            self.assertLessEqual({PROVED, REFUTED}, {x[2] for x in select(bulk_cases, (i,)).values()}, i)


@fx.real_library_check
class Kernel(WrongSearch, unittest.TestCase):
    def pairs(self, *names):
        return [CASES[n] for n in names]

    def test_no_store_is_a_rewrite_without_its_value(self):
        self.refused(self.pairs("copy_deleted"), region_bulk_search, rewrites=lambda mem, e: True)

    def test_a_load_after_the_store_reads_the_new_bytes(self):
        """`move_words_early` loads the second word after the first store, and the ranges can overlap."""
        real = region_bulk_search.behind

        def wrong(mem, e, at, old):
            # As if the store left each other value in the memory.
            after = real(mem, e, at, old)
            return after.but(dirty=[], held=[*after.held, *mem.held], parts=[*after.parts, *mem.parts])
        self.refused(self.pairs("move_words_early"), region_bulk_search, behind=wrong)


class Theorems(test_memory.Theorems):
    FILES = ("MemoryBulk", "MemoryBulkSpec", "MemoryOverlap", "MemoryChoice", "MemorySites", "MemoryUnread", "MemoryResize", "MemorySim",
             "MemoryWeave")


class Verifier(test_stores.Verifier):
    """MachineVerifier of the pin accepts both sides of each pair."""
    TABLE = bulk_cases


if __name__ == "__main__":
    unittest.main()
