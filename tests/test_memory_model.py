"""The identity of the memory model, and evidence that belongs to another model (28D08, 28D12 and 28D13).

`Model` makes evidence for a few pairs with the product. Then each test changes one part of the meaning: in the evidence, with
each digest computed again, or in the checker, as a later version of the tool would do. Strict replay must refuse the evidence.
"""
import types
import unittest
from unittest.mock import patch

# This import gives the path of the product modules.
from byte_model import ModelPairs
import bulk_cases
import memory_cases
import region_fixtures as fx
import region_memory
import region_replay
import store_cases
import summary_cases
import test_memory
from flag_cases import PROVED, REFUTED
from region_core import contract
from region_core.canon import digest

# Name: the table that has the pair.
PAIRS = {"forward_apart": memory_cases, "frame_forward": memory_cases, "branch_used": memory_cases, "adjacent_byte": memory_cases,
         "order_apart": store_cases, "copy_two": bulk_cases, "copy_first_byte": bulk_cases, "region_keeps": summary_cases}
# One other value for each entry of the model. The first four are those of a concurrent model.
OTHER = dict(model="concurrent", scope="one-workgroup", interference="other-waves", observed="each event", modelVersion=4,
             layout="big-endian", stores="each space is its own", constants="each byte can change", aliases="no two pointers are equal",
             objects="each pointer is valid", copies="each byte alone", observation="each event", alias="no-alias",
             validity="assumed", bytes="with-undef")
# These entries depend on the pair, so they are not in `MODEL`: the name of the value in region_memory.py.
OUTSIDE = dict(observed="OBSERVED", layout="LAYOUT")


def another(key, value):
    """The checker with another value for one entry of the model."""
    return patch.object(region_memory, OUTSIDE[key], value) if key in OUTSIDE else patch.dict(region_memory.MODEL, {key: value})


def build():
    return {n: t.build()[n] for n, t in PAIRS.items()}


@fx.real_library_check
class Model(ModelPairs, unittest.TestCase):
    TABLE, IDS = types.SimpleNamespace(build=build, ID={"28D13": tuple(PAIRS)}), ("28D13",)

    # 28D12

    def test_each_entry_is_a_part_of_the_identity(self):
        self.assertEqual(set(OTHER), {*region_memory.MODEL, *OUTSIDE})
        graphs, made = test_memory.documents("f", *build()["forward_apart"][:2])
        for key, value in OTHER.items():
            with another(key, value):
                _, other = test_memory.documents("f", *build()["forward_apart"][:2])
            self.assertNotEqual(digest(made["memory"]), digest(other["memory"]), key)
            self.assertNotEqual(region_replay.function_key(made, graphs), region_replay.function_key(other, graphs), key)

    # 28D13

    def test_an_unknown_effect_is_never_a_calculation(self):
        table = memory_cases.build()
        for name in ("effect_volatile_load", "effect_atomic_rmw", "effect_fence", "effect_no_operand"):
            pair = table[name]
            texts = [store_cases.module({name: x}) for x in pair[:2]]
            rows = [region_replay.project(t, name, s, other=lambda o=o: o) for t, s, o in zip(texts, ("old", "new"), texts[::-1])]
            docs = [r[2].doc for r in rows]
            profiles = [r[1] for r in rows]
            memory = region_memory.contract(*docs, profiles)
            self.assertEqual((memory["accesses"], "observed" in memory), ("unmodeled", False), name)
            self.assertEqual(contract.memory_gaps(dict(memory=memory)), ["memory-semantics"], name)
            self.assertTrue(region_memory.gap(*docs, profiles), name)
            # The semantic profile names the memory, so the pair has no key of a pure function.
            self.assertIn("-memory-", region_replay.semantic_profile(rows[0][2], rows[1][2]), name)

    # 28D08 and the effects of 28D13

    def test_the_table(self):
        self.assertEqual({x[2] for x in build().values()}, {PROVED, REFUTED})
        self.assertIsNone(contract.build.__kwdefaults__["memory"])


if __name__ == "__main__":
    unittest.main()
