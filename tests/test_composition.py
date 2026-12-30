"""Composition across regions, loops with memory, and effects that nothing can cross (28D05 to 28D07).

The production classes run the pairs of composition_cases.py through `gmir diff` and strict replay, and compare each verdict
with byte_model.py.
"""
import json
import types
import unittest

# This import gives the path of the product modules.
from byte_model import ModelPairs, select
import composition_cases
from flag_cases import PROVED, REFUTED
import native_report
import region_fixtures as fx
import test_stores

CASES = composition_cases.build()


@fx.real_library_check
class Regions(ModelPairs, unittest.TestCase):
    """28D05: a read, an operation and a write in three regions. The function returns the same value on both sides."""
    TABLE, IDS = composition_cases, ("28D05",)

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_proof_has_three_regions(self):
        for name in ("chain", "diamond"):
            doc = json.loads((self.evidence(name) / "memory.json").read_bytes())
            self.assertGreaterEqual(sum(bool(b["steps"]) for b in doc["blocks"]), 3, name)
            self.assertEqual(self.rows[name]["scope"], "Function")

    def test_one_wrong_byte_is_the_difference(self):
        for name in self.known("chain_byte", "diamond_byte"):
            function = self.rows[name]["function"]
            self.assertEqual(function["ends"], dict(old="returns", new="returns"), name)
            self.assertTrue(self.witness(name)[1]["probes"], name)

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_fact_of_another_region_is_a_part_of_the_evidence(self):
        """Without the relation at the entry of a block, the kernel refuses the proof of this block.

        In `chain` this is the relation of the registers. In `copy_then_load` it is the relation of the memories.
        """
        def forget(d):
            d["entry"] = [d["entry"][0]] * len(d["entry"])
        self.rejected("copy_then_load", "memory.json", forget, "Lean rejected")

        def lost(d):
            d["gamma"] = [d["gamma"][0]] * len(d["gamma"])
        self.rejected("chain", "memory.json", lost, "Lean rejected")


@fx.real_library_check
class Loops(ModelPairs, unittest.TestCase):
    """28D06: no, one and several executions of a loop that changes at most 12 bytes."""
    TABLE, IDS = composition_cases, ("28D06",)

    def test_each_loop_duty_is_closed(self):
        for name in self.known("loop_none", "loop_one", "loop_three", "loop_bounded"):
            self.assertEqual((self.rows[name]["status"], self.rows[name]["scope"]), (PROVED, "Function"), name)

    def test_the_number_of_executions_is_the_difference(self):
        for name in self.known("loop_none_one", "loop_one_none", "loop_one_less", "loop_one_more", "loop_bounded_less", "loop_bounded_more"):
            self.assertEqual((self.rows[name]["status"], self.rows[name]["function"]["ends"]["old"]), (REFUTED, "returns"), name)

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_relation_of_the_loop_is_a_part_of_the_evidence(self):
        def forget(d):
            d["gamma"][1] = d["gamma"][0]
        self.rejected("loop_bounded", "memory.json", forget, "Lean rejected")


@fx.real_library_check
class Refusals(ModelPairs, unittest.TestCase):
    """28D07: no value goes past an unknown or a synchronizing effect, and no such effect is deleted."""
    TABLE, IDS = composition_cases, ("28D07",)
    # MachineVerifier needs a memory operand. These texts test only that the reader does not guess one.
    ILLEGAL = tuple(n for n in CASES if n.endswith("_no_operand"))

    def test_each_effect_is_named(self):
        self.reasons({f"{way}_{name}": reason for way in ("past", "gone", "kept")
                      for name, (_, reason) in composition_cases.BARRIERS.items()})

    def test_no_function_has_a_claim(self):
        for name, row in self.rows.items():
            self.assertNotIn(row.get("basis"), ("function-theorem", "function-refutation"), name)


class Table(unittest.TestCase):
    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(select(composition_cases, composition_cases.ID)), set(CASES))
        self.assertEqual([*Regions.IDS, *Loops.IDS, *Refusals.IDS], sorted(composition_cases.ID))
        for i in ("28D05", "28D06"):
            self.assertLessEqual({PROVED, REFUTED}, {x[2] for x in select(composition_cases, (i,)).values()}, i)


class Verifier(test_stores.Verifier):
    """MachineVerifier of the pin accepts both sides of each pair. A store without a memory operand is no legal MIR: that text
    tests only that the reader does not guess an operand."""
    TABLE = types.SimpleNamespace(build=lambda: {n: x for n, x in CASES.items() if not n.endswith("_no_operand")})


if __name__ == "__main__":
    unittest.main()
