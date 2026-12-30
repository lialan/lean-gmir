"""Forwarding, dead stores and accesses with other sizes in the function theorem (28C10 to 28C13).

The production classes run the pairs of resize_cases.py through `gmir diff` and strict replay, and compare each verdict with
byte_model.py. In `Kernel` one rule of the search is wrong, and Lean refuses each proposal.
"""
import unittest

# This import gives the path of the product modules.
from byte_model import run, ModelPairs, WrongSearch, select
import native_report
import region_fixtures as fx
import region_weave_search
import resize_cases
import store_cases
import test_memory
import test_stores
from flag_cases import OPEN, PROVED, REFUTED

CASES = resize_cases.build()


@fx.real_library_check
class Forward(ModelPairs, unittest.TestCase):
    """28C10: a load gets the stored value. The store stays."""
    TABLE, IDS = resize_cases, ("28C10",)

    def test_the_deleted_store_is_the_difference(self):
        self.assertTrue(self.witness("forward_deleted")[1]["probes"])


@fx.real_library_check
class Parts(ModelPairs, unittest.TestCase):
    """28C11: a load gets a part of a stored value, or parts of several values."""
    TABLE, IDS = resize_cases, ("28C11",)

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_changed_output_is_rejected(self):
        """The kernel computes the bits of each new value, so it refuses another pair of registers."""
        self.assertTrue(self.steps("part_load_join", "weave"))

        def outs(d):
            rows = [s for b in d["blocks"] for s in b["steps"] if s["rule"] == "weave" and s["outs"]]
            self.assertTrue(rows)
            for s in rows:
                for o in s["outs"]:
                    o[1] += 1
        self.rejected("part_load_join", "memory.json", outs, "Lean rejected")

        def parts(d):
            # As if no stored value were known.
            for m in d["memories"]:
                m["parts"], m["held"] = [], []
        self.rejected("part_two", "memory.json", parts, "Lean rejected")


@fx.real_library_check
class Dead(ModelPairs, unittest.TestCase):
    """28C12: a later store writes each byte before something reads it."""
    TABLE, IDS = resize_cases, ("28C12",)

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_covered_bytes_are_a_part_of_the_evidence(self):
        # A store of a part of a different range leaves the other bytes different (`MemRel.trim`). Only two ranges of which
        # none contains the other need `split`.
        self.assertTrue(self.steps("dead_two", "weave"))
        self.assertTrue(self.steps("dead_over", "split"))

        def clean(d):
            for m in d["memories"]:
                m["dirty"] = []
        for name in ("dead_full", "dead_two", "dead_over"):
            self.rejected(name, "memory.json", clean, "Lean rejected")

        def whole(d):
            for b in d["blocks"]:
                b["steps"] = [s for s in b["steps"] if s["rule"] != "split"]
        self.rejected("dead_over", "memory.json", whole, "Lean rejected")


@fx.real_library_check
class Merged(ModelPairs, unittest.TestCase):
    """28C13: neighbors become one access, and one access becomes neighbors."""
    TABLE, IDS = resize_cases, ("28C13",)

    def test_the_reasons_of_the_counterexamples(self):
        # A store into a hole or into another object changes a byte that the caller can write. A load there has no value to
        # compare, so the entry state has no permission for it.
        ends = dict(merge_weak_aligned="undefined", merge_load_beyond_short="undefined", merge_load_hole_short="undefined",
                    merge_hole="returns", merge_two_objects="returns", merge_halves_swapped="returns",
                    merge_constants_order="returns", merge_paths_skipped="returns", merge_values="returns")
        for name in self.known(*ends):
            end = ends[name]
            self.assertEqual(self.rows[name]["function"]["ends"]["new"], end, name)
            self.assertEqual(bool(self.changed_bytes(name, run)), end == "returns", name)
        for name, needed in (("merge_load_beyond_short", (0, 1)), ("merge_load_hole_short", (0, 3))):
            inputs, memory = self.witness(name)
            base = inputs["$vgpr0_vgpr1"]
            _, rights = test_memory.memory_bytes(memory)
            readable = {i for i in range(4) if rights.get((0, base + i))}
            self.assertTrue(set(needed) <= readable < set(range(4)), name)

    def test_an_unknown_end_of_the_range_has_no_verdict(self):
        """The two halves can be the last and the first bytes of the space. Then the merged access is undefined."""
        for name in ("merge_weak", "merge_weak_local"):
            self.assertEqual(self.cases[name][2], OPEN)
            self.unsupported(name, self.rows[name])

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_changed_alignment_is_rejected(self):
        def weak(d):
            for x in d["instrs"]:
                x["opKey"] = x["opKey"].replace("align 4", "align 2")
        self.rejected("merge_halves", "graph.old.json", weak, "graph.")


class Table(unittest.TestCase):
    def test_part_load_poison_in_the_other_byte(self):
        """28C11. The narrow read is defined even when the word is poison."""
        old, new, expected = CASES["part_load"]
        self.assertEqual(expected, OPEN)
        cells = {(0, 0x1000): None, (0, 0x1001): 0x42, (0, 0x1002): 0, (0, 0x1003): 0}
        state = test_memory.State({"$vgpr0_vgpr1": 0x1000}, cells, dict.fromkeys(cells, 1))
        self.assertEqual(run(old, state), (0x42, cells))
        self.assertEqual(run(new, state), (None, cells))

    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(select(resize_cases, resize_cases.ID)), set(CASES))
        self.assertEqual([*Forward.IDS, *Parts.IDS, *Dead.IDS, *Merged.IDS], sorted(resize_cases.ID))
        for i in resize_cases.ID:
            self.assertLessEqual({PROVED, REFUTED}, {x[2] for x in select(resize_cases, (i,)).values()}, i)

    def test_part_word_byte_order(self):
        old, new, expected = CASES["part_word_swapped"]
        self.assertEqual(expected, REFUTED)
        self.assertEqual([run(x, test_memory.State(*test_memory.word_state()))[0] for x in (old, new)], [0x2233, 0x3322])


class Verifier(test_stores.Verifier):
    TABLE = resize_cases


@fx.real_library_check
class Kernel(WrongSearch, unittest.TestCase):
    def pairs(self, *names):
        return [CASES[n] for n in names]

    def test_no_range_without_an_end(self):
        self.refused(self.pairs("merge_weak", "merge_weak_local", "merge_weak_aligned"), region_weave_search.Origins,
                     steady=lambda self, e, r: True)

    def test_no_byte_without_a_permission(self):
        """The new load also reads two bytes that the old side does not use. Nothing uses its value."""
        wide = [store_cases.lines(x, "%r", "i16", False) for x in (
            "%r = load i16 %p, align 4", "%v = load i32 %p\n%r = load i16 %p, align 4")]
        self.refused([wide], region_weave_search.Origins, grants=lambda self, e, span, clean, i: True)

    def test_no_other_bytes(self):
        self.refused(self.pairs("merge_halves_swapped", "merge_constants_order"), region_weave_search.Origins,
                     repeats=lambda self, span, f: True)

    def test_no_other_value(self):
        self.refused(self.pairs("part_two_swapped", "part_over_stale", "part_load_join_swapped"), region_weave_search,
                     same=lambda f, g: g is not None)

    def test_no_byte_that_a_store_changed(self):
        """The new load runs before the store. The old byte at %a is a byte of %y already."""
        real, start = region_weave_search.Origins.grants, "%a = %p + 1\n"
        moved = [store_cases.lines(start + x, "%r", "i8", False) for x in (
            "store i32 %y, %p\n%r = load i8 %a", "%r = load i8 %a\nstore i32 %y, %p")]
        self.refused([moved], region_weave_search.Origins,
                     grants=lambda self, e, span, clean, i: real(self, e, span, False, i))


class Theorems(test_memory.Theorems):
    FILES = ("MemoryWeave", "MemoryOrigin", "MemoryResize", "MemorySim", "MemoryAlias")


if __name__ == "__main__":
    unittest.main()
