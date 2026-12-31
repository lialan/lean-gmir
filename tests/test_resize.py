"""Forwarding, dead stores and accesses with other sizes in the function theorem (28C10 to 28C13).

The production classes run the pairs of resize_cases.py through `gmir diff` and strict replay, and compare each verdict with
byte_model.py.
"""
import unittest

# This import gives the path of the product modules.
from byte_model import run, ModelPairs, select
import region_fixtures as fx
import resize_cases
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


@fx.real_library_check
class Dead(ModelPairs, unittest.TestCase):
    """28C12: a later store writes each byte before something reads it."""
    TABLE, IDS = resize_cases, ("28C12",)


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


class Theorems(test_memory.Theorems):
    FILES = ("MemoryWeave", "MemoryOrigin", "MemoryResize", "MemorySim", "MemoryAlias")


if __name__ == "__main__":
    unittest.main()
