"""MachineVerifier of the LLVM pin accepts the production pairs of pointer_cases, load_cases, memory_cases, bulk_cases, object_cases
and test_memory_contract.

The production classes write these pairs with `store_cases.module`, `legal_pairs.text` or `object_cases.module`: the functions are from before the legalizer,
and each function declares its input registers. The other case tables with memory have a class `Verifier` in their own test module.
"""
import re
import subprocess
import types
import unittest

import bulk_cases
import legal_mir
import legal_pairs
import load_cases
import memory_cases
import object_cases
import pointer_cases
import region_fixtures as fx
import store_cases
import test_bulk
import test_loads
import test_memory
import test_memory_contract
import test_pointers
import test_stores

ONE = "must have one mem operand"
# A form that LLVM rejects: pair -> the side and the message. The tool gives no verdict for these pairs (28B04, `missing-memory-operand` and `register-alias`).
ILLEGAL = {
    "effect_no_operand": (0, ONE), "operand_missing": (0, ONE), "operand_two": (0, ONE), "operand_two_different": (0, ONE),
    "operand_store_operand": (0, "Missing mayStore flag"), "operand_equal_size": (0, "must have a narrower memory type"),
    "operand_too_wide": (0, "memory size cannot exceed result size"), "operand_unknown_size": (0, "unknown LocationSize"),
    # A loop that reads the input registers again. LLVM permits no such live-in register of a block after the entry.
    "shared_loop_late": (0, "MBB has allocatable live-in")}
ILLEGAL |= {n + "_new": (1, why) for n, (_, why) in ILLEGAL.items() if n != "shared_loop_late"}


def legal(table):
    """The table without the pairs of ILLEGAL. A legal side of such a pair stays, in the place of the other one."""
    return types.SimpleNamespace(build=lambda: {
        n: (c[1 - ILLEGAL[n][0]],) * 2 if n in ILLEGAL else c for n, c in table.build().items()})


class Pointers(test_stores.Verifier):
    TABLE = legal(pointer_cases)


class Loads(test_stores.Verifier):
    TABLE = legal(load_cases)


class Memory(test_stores.Verifier):
    TABLE = legal(memory_cases)


class Bulk(test_stores.Verifier):
    TABLE = legal(bulk_cases)


@unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
class Forms(unittest.TestCase):
    def test_the_pairs_of_the_contract(self):
        for side in (0, 1):
            text = legal_pairs.text({n: c[side] for n, c in test_memory_contract.PAIRS.items()})
            self.assertIsNone(legal_mir.errors(fx.LLC, text))

    def test_the_pairs_of_objects(self):
        """`frame_undeclared` has no stack table, so LLVM cannot read it. The tool gives it no verdict."""
        pairs = {n: c for n, c in object_cases.build().items() if n != "frame_undeclared"}
        for side in (0, 1):
            self.assertIsNone(legal_mir.errors(fx.LLC, object_cases.module({n: c[side] for n, c in pairs.items()})))
        found = object_cases.build()["frame_undeclared"]
        self.assertEqual(found[2], "OPEN")
        self.assertIn("undefined stack object", legal_mir.errors(fx.LLC, object_cases.module({"f": found[0]})) or "")
        self.assertIsNotNone(legal_mir.errors(fx.LLC, legal_pairs.LISTED.sub("", re.sub(
            r"(?m)^    liveins: .*\n", "", object_cases.module({"f": pairs["assert_mask_p1"][0]})))))

    def test_each_illegal_form_has_its_reason_and_no_verdict(self):
        tables = {**load_cases.build(), **memory_cases.build()}
        for name, (side, reason) in ILLEGAL.items():
            with self.subTest(name):
                self.assertEqual(tables[name][2], "OPEN")
                text = store_cases.module({"f": tables[name][side]})
                if legal_pairs.TRACKED not in text:
                    text = text.replace(legal_pairs.SSA, legal_pairs.SSA + legal_pairs.TRACKED)
                errors = legal_mir.errors(fx.LLC, text) or ""
                if reason == "unknown LocationSize" and reason not in errors:
                    # LocationSize::getValue asserts first in CI. Without assertions
                    # MachineVerifier instead diagnoses the size of this G_LOAD.
                    version = subprocess.check_output([fx.LLC, "--version"], text=True)
                    self.assertNotIn("with assertions", version)
                    self.assertIn("G_LOAD", errors)
                    self.assertIn("load unknown-size", errors)
                    reason = "Bad machine code: load memory size cannot exceed result size"
                self.assertIn(reason, errors)


class Writers(unittest.TestCase):
    def test_the_product_gets_the_text_that_the_verifier_reads(self):
        """`Integers` has the layout of the target. The rest of its text is the same."""
        groups = [test_pointers.Global, test_pointers.Private, test_pointers.Each, test_pointers.Spaces,
                  test_loads.LoadPairs, test_memory.MemoryPairs, test_bulk.Copies, test_bulk.Moves, test_bulk.Fills]
        for group in groups:
            self.assertIs(group.MODULE, store_cases.module, group)
        pair = {"f": pointer_cases.build()["round_trip_p1"][0]}
        self.assertEqual(test_pointers.Integers.MODULE(pair).replace(test_pointers.LAYOUT, fx.LAYOUT), store_cases.module(pair))


if __name__ == "__main__":
    unittest.main()
