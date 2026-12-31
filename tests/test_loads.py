"""Loads, extensions and memory operands in the function theorem (28B01 to 28B08).

The production classes run the pairs of load_cases.py through `gmir diff` and strict replay.
`Reader` and `Views` test the importer.
"""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import load_cases
import native_report
import region_fixtures as fx
import store_cases
import test_memory
from test_region_report import environment, replay
from test_regions import gmir

CASES = load_cases.build()


def select(*ids):
    names = [n for i in ids for n in load_cases.ID[i]]
    return {n: c for n, c in CASES.items() if any(n == x or x[-1] == "*" and n.startswith(x[:-1]) for x in names)}


class LoadPairs(test_memory.MemoryPairs):
    """`IDS` selects the pairs of one class."""

    @classmethod
    def setUpClass(cls):
        with patch.object(test_memory, "select", select):
            super().setUpClass()


class Bytes(LoadPairs, unittest.TestCase):
    """28B01 to 28B03: byte order, the number of bytes and the alignment."""
    IDS = ("28B01", "28B02", "28B03")

    def test_the_reason_of_a_refutation_is_the_access(self):
        """The registers of `wide_read` have equal values. The new side reads bytes that the old side does not read."""
        for name in self.known("wide_read", "align_raised", "align_raised_word", "extending_new", "any_extending_new"):
            self.assertEqual(self.rows[name]["function"]["ends"], dict(old="returns", new="undefined"), name)
        inputs, memory = self.witness("wide_read")
        _, rights = test_memory.memory_bytes(memory)
        base = inputs["$vgpr0_vgpr1"]
        self.assertIn((0, base), rights)
        self.assertFalse({(0, base + k) for k in range(4)} <= rights.keys())


class Operands(LoadPairs, unittest.TestCase):
    """28B04: missing, contradictory, unknown and multiple memory operands, and each address space."""
    IDS = ("28B04",)
    # The gaps that LLVM rejects. The pipeline names them too, because it reads the text and does not run MachineVerifier.
    ILLEGAL = tuple(f"operand_{n}{s}" for s in ("", "_new") for n in
                    ("missing", "two", "two_different", "store_operand", "equal_size", "too_wide", "unknown_size"))
    REASON = dict(missing="missing-memory-operand", two="multiple-memory-operands", two_different="multiple-memory-operands",
                  other_space="contradictory-memory-operand", no_space="contradictory-memory-operand",
                  store_operand="contradictory-memory-operand", equal_size="contradictory-memory-operand",
                  too_wide="contradictory-memory-operand", unknown_size="unmodeled-memory-operand",
                  target_flag="unmodeled-memory-attribute",
                  dereferenceable="unmodeled-memory-attribute", invariant="unmodeled-memory-attribute",
                  volatile="volatile-effect", atomic="atomic-effect")

    def test_each_gap_has_a_name(self):
        for name in self.REASON:
            for suffix in ("", "_new"):
                if f"operand_{name}{suffix}" not in self.ILLEGAL:
                    self.unsupported(name, self.rows[f"operand_{name}{suffix}"])


class Extensions(LoadPairs, unittest.TestCase):
    """28B05: a load and its extension."""
    IDS = ("28B05",)


class Shared(LoadPairs, unittest.TestCase):
    """28B05 with the registers of real AMDGPU tests: $vgpr0 is a part of the address $vgpr0_vgpr1.

    The condition `Builder.separate` applies to each function, so there are pairs with several blocks, two exits and a loop."""
    IDS = ("views",)
    # A physical register is live into a block of the loop. No pass before register allocation writes this: no verdict.
    ILLEGAL = ("shared_loop_late",)

    def test_the_reasons(self):
        for name in ("late", "read_later", "stale", "input", "input_wrong"):
            self.unsupported(name, self.rows["shared_" + name])


class Ranges(LoadPairs, unittest.TestCase):
    """28B06: known bits, ranges and sign bits of the value that one load gave."""
    IDS = ("28B06",)

    def test_the_counterexample_of_a_small_mask(self):
        """28B06: without the mask 127, a byte with the bit 0x80 has another result."""
        _, memory = self.witness("mask_zero_small")
        (_, _, byte), = memory["cells"]
        self.assertTrue(byte & 0x80)


class HighBits(LoadPairs, unittest.TestCase):
    """28B07: the high bits without a rule."""
    IDS = ("28B07",)


class Repeated(LoadPairs, unittest.TestCase):
    """28B08: two loads of one address."""
    IDS = ("28B08",)

    def test_the_reasons(self):
        for name in ("repeat_volatile", "repeat_uninitialized"):
            self.unsupported(name, self.rows[name])


class Reader(unittest.TestCase):
    """The importer. No Lean."""

    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(select(*load_cases.ID)), set(CASES))
        self.assertEqual(sorted(load_cases.ID), [*(f"28B0{k}" for k in range(1, 9)), "views"])
        self.assertEqual({i for c in (Bytes, Operands, Extensions, Shared, Ranges, HighBits, Repeated) for i in c.IDS},
                         set(load_cases.ID))


@fx.real_library_check
class Views(unittest.TestCase):
    """Two names of one register: when the order of the accesses makes them harmless."""
    LOAD = "%1:_(i32) = G_LOAD %0(p1) :: (load (s32), addrspace 1)"
    RET = "S_ENDPGM 0, implicit $vgpr0"

    def test_a_function_without_memory(self):
        """The condition also holds for a function that only calculates."""
        def body(shift):
            return ["bb.0:", "%0:_(i64) = COPY $vgpr0_vgpr1", f"%1:_(i64) = G_CONSTANT i64 {shift}", "%2:_(i64) = G_LSHR %0, %1(i64)",
                    "%3:_(i32) = G_TRUNC %2(i64)", "$vgpr0 = COPY %3(i32)", self.RET]
        plain = ["bb.0:", "%0:_(i64) = COPY $vgpr0_vgpr1", "%3:_(i32) = G_TRUNC %0(i64)", "$vgpr0 = COPY %3(i32)", self.RET]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "before.mir").write_text(store_cases.module(dict(same=body(0), other=body(1))))
            (root / "after.mir").write_text(store_cases.module(dict(same=plain, other=plain)))
            done = gmir("diff", root / "before.mir", root / "after.mir", "--forward", "--output", root / "out", env=environment({}))
            native_report.completed(done)
            rows = native_report.functions(root / "out")
            self.assertEqual({n: (r["status"], r["scope"]) for n, r in rows.items()},
                             dict(same=("PROVED", "Function"), other=("REFUTED", "Function")))
            code, answer, err = replay(root / "out")
            self.assertEqual((code, answer and answer["status"]), (0, "ACCEPTED"), err)


class Theorems(test_memory.Theorems):
    FILES = ("LoadFacts", "MemoryLoad", "MemorySim")


if __name__ == "__main__":
    unittest.main()
