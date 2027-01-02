"""Stores, overlaps, alias facts and facts of several blocks in the function theorem (28C01 to 28C09).

The production classes run the pairs of store_cases.py through `gmir diff` and strict replay. `Reader`
tests the importer.
"""
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import native_report
import region_fixtures as fx
import store_cases
import test_memory
from slots import each
from gmir_cli import gmir, replay

CASES = store_cases.build()
def select(*ids):
    names = [n for i in ids for n in store_cases.ID[i]]
    return {n: c for n, c in CASES.items() if any(n == x or x[-1] == "*" and n.startswith(x[:-1]) for x in names)}


class StorePairs(test_memory.MemoryPairs):
    """`IDS` selects the pairs of one class."""
    MODULE = staticmethod(store_cases.module)

    @classmethod
    def setUpClass(cls):
        with patch.object(test_memory, "select", select):
            super().setUpClass()


@fx.real_library_check
class Overlap(StorePairs, unittest.TestCase):
    """28C01: a byte inside a word."""
    IDS = ("28C01",)


@fx.real_library_check
class Narrow(StorePairs, unittest.TestCase):
    """28C02: a store of fewer bits than the register has."""
    IDS = ("28C02",)

    def test_only_the_memory_type_is_written(self):
        """The wider store also changes the next bytes. For `narrow_wide` they are the only difference."""
        inputs, memory = self.witness("narrow_wide")
        base = inputs["$vgpr0_vgpr1"]
        self.assertTrue(memory["probes"] and {a - base for _, a in memory["probes"]} <= {1, 2, 3}, memory)


@fx.real_library_check
class Indexed(StorePairs, unittest.TestCase):
    """28C03: a store with an address update."""
    IDS = ("28C03",)

    def test_a_dead_update_keeps_the_store(self):
        """No register differs in these two counterexamples. The bytes at the address do."""
        for name in self.known("index_dead_deleted", "index_dead_deleted_register", "index_mode_dead"):
            self.assertTrue(self.witness(name)[1]["probes"], name)


@fx.real_library_check
class Vectors(StorePairs, unittest.TestCase):
    """28C04: a vector access is one access to its complete range, and each lane has its own bytes."""
    IDS = ("28C04",)
    GAPS = dict(vector_undefined="ambiguous-undefined-value", vector_pointers="unmodeled-memory-operand",
                vector_volatile="volatile-effect")

    def test_each_gap_has_a_name(self):
        for name in self.GAPS:
            self.unsupported(name, self.rows[name])

    def test_a_poison_lane_is_the_difference(self):
        inputs, memory = self.witness("vector_poison_back")
        base = inputs["$vgpr0_vgpr1"]
        self.assertTrue(memory["probes"] and {a - base for _, a in memory["probes"]} <= {4, 5, 6, 7}, memory)


@fx.real_library_check
class Real(unittest.TestCase):
    """A real output of the AMDGPU prelegalizer combiner: one lane of a vector load becomes a load of this lane."""
    FILES = fx.ROOT / "tests/gmir/fixtures/memory/combine-extract-vector-load"
    CONSTANT = {"test_ptradd_crash__offset_smaller", "test_ptradd_crash__offset_wider"}     # The address is the constant 0.
    PROVED = {*CONSTANT, "extracting_vec_elt_with_const_idx_preserves_load_mmo_pointer"}

    def test_the_workload_and_its_mutants(self):
        outputs = [(self.FILES / (n + ".mir")).read_text() for n in ("before", "after")]
        # LLVM's test returns the loaded value in an SGPR, which has one value for the wave. The claim is about one lane, so the tool refuses this.
        leave = "$sgpr0 = COPY %3(s32)\n    SI_RETURN_TO_EPILOG implicit $sgpr0\n"
        texts = [text.replace(leave, leave.replace("sgpr", "vgpr")) for text in outputs]
        self.assertTrue(all(text.count(leave) == 3 for text in outputs))

        def at(k, address):
            """The snapshot with another constant address in the two functions."""
            old = "%0:_(p1) = G_CONSTANT i64 0\n" if k == 0 else "%7:_(p1) = G_CONSTANT i64 12\n"
            self.assertEqual(texts[k].count(old), 2)
            return texts[k].replace(old, old.split("i64")[0] + f"i64 {address}\n")
        with tempfile.TemporaryDirectory() as tmp:
            def one(case):
                name, *sides = case
                folder = Path(tmp) / name
                folder.mkdir()
                for which, text in zip(("before", "after"), sides, strict=True):
                    (folder / (which + ".mir")).write_text(text)
                run = gmir("diff", folder / "before.mir", folder / "after.mir", "--forward", "--output", folder / "out")
                native_report.completed(run)
                rows = native_report.functions(folder / "out")
                code, answer, error = replay(folder / "out")
                self.assertEqual(code, 0, error)
                again = {x["name"]: x["claim"]["status"] for x in native_report.manifests(folder / "out", answer)}
                self.assertEqual({n: rows[n]["status"] for n in self.PROVED}, {n: again[n] for n in self.PROVED})
                if name == "uniform":
                    for n in self.CONSTANT:
                        self.assertEqual(rows[n]["reason"], "the uniform register SGPR0 gets a value that can be different in each lane: "
                                                            "it depends on G_LOAD at MI #2")
                return {n: rows[n]["status"] for n in self.PROVED if rows[n].get("scope") == "Function"}
            uniform, real, null, moved, wrong = each(one, (
                ("uniform", *outputs), ("real", *texts), ("null", texts[0], at(1, 8)), ("moved", at(0, 4096), at(1, 4108)), ("wrong", at(0, 4096), at(1, 4104))))
        self.assertEqual(uniform, {})
        self.assertEqual(real, dict.fromkeys(self.PROVED, "PROVED"))
        # The lane 2 for the lane 3. No object is at address 0, so there this is no counterexample, and no rule proves it.
        self.assertEqual(null.keys() & self.CONSTANT, set())
        self.assertEqual({moved[n] for n in self.CONSTANT}, {"PROVED"})
        self.assertEqual({wrong[n] for n in self.CONSTANT}, {"REFUTED"})


    def test_dead_undefined_lanes_and_wrong_lanes(self):
        """The combiner removes a shuffle and its undefined operand. Each wrong output has another lane.

        No other instruction uses the lanes of the undefined operand. So a refutation removes this choice
        (GMIR/MemoryUnread.lean) and does not enumerate its values."""
        files = fx.ROOT / "tests/gmir/fixtures/memory/prelegalizer-combiner-shuffle"
        before, after = ((files / (n + ".mir")).read_text() for n in ("before", "after"))
        wrong = after
        changes = {"shuffle_vector_to_extract": ("%10(s16), %11(s16), %12(s16)\n", "%11(s16), %10(s16), %12(s16)\n"),
                   "shuffle_vector_to_extract2": ("G_BUILD_VECTOR %8(s16), %9(s16)\n", "G_BUILD_VECTOR %9(s16), %8(s16)\n"),
                   "shuffle_vector_to_extract_odd_elements": ("G_BUILD_VECTOR %5(s16), %6(s16), %7(s16)\n", "G_BUILD_VECTOR %5(s16), %7(s16), %6(s16)\n"),
                   "shuffle_vector_to_copy": ("%7:_(s32) = G_CONSTANT i32 8\n", "%7:_(s32) = G_CONSTANT i32 10\n")}
        for good, bad in changes.values():
            self.assertEqual(wrong.count(good), 1, good)
            wrong = wrong.replace(good, bad)
        with tempfile.TemporaryDirectory() as tmp:
            def one(case):
                name, text = case
                folder = Path(tmp) / name
                folder.mkdir()
                (folder / "after.mir").write_text(text)
                run = gmir("diff", files / "before.mir", folder / "after.mir", "--forward", "--output", folder / "out")
                native_report.completed(run)
                rows = native_report.functions(folder / "out")
                code, answer, error = replay(folder / "out")
                self.assertEqual(code, 0, error)
                again = {x["name"]: x["claim"]["status"] for x in native_report.manifests(folder / "out", answer)}
                return {n: (rows[n]["status"], rows[n].get("scope"), again[n]) for n in changes}
            right, other = each(one, (("right", after), ("wrong", wrong)))
        self.assertIn("IMPLICIT_DEF", before)
        self.assertEqual(right, dict.fromkeys(changes, ("PROVED", "Function", "PROVED")))
        self.assertEqual(other, dict.fromkeys(changes, ("REFUTED", "Function", "REFUTED")))


@fx.real_library_check
class Widths(StorePairs, unittest.TestCase):
    """28C05: adjacent ranges, one common byte, and equal starts with different sizes."""
    IDS = ("28C05",)


@fx.real_library_check
class Order(StorePairs, unittest.TestCase):
    """28C06 and 28C07: a store between a store and a load."""
    IDS = ("28C06", "28C07")

    def test_the_counterexamples_have_overlaps(self):
        inputs, _ = self.witness("order_free")
        self.assertEqual(inputs["$vgpr0_vgpr1"], inputs["$vgpr2_vgpr3"])
        for name in self.known("distinct_weak", "distinct_half"):
            inputs, _ = self.witness(name)
            gap = abs(inputs["$vgpr0_vgpr1"] - inputs["$vgpr2_vgpr3"])
            self.assertIn(gap, (1, 2, 3), name)


@fx.real_library_check
class Ranges(StorePairs, unittest.TestCase):
    """28C08: a constant and a symbolic offset."""
    IDS = ("28C08",)


@fx.real_library_check
class Paths(StorePairs, unittest.TestCase):
    """28C09: a fact of one block in another block."""
    IDS = ("28C09",)


class Reader(unittest.TestCase):
    """The importer. No Lean."""

    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(select(*store_cases.ID)), set(CASES))
        self.assertEqual(sorted(store_cases.ID), [f"28C0{k}" for k in range(1, 10)])
        classes = (Overlap, Narrow, Indexed, Vectors, Widths, Order, Ranges, Paths)
        self.assertEqual(sorted(i for c in classes for i in c.IDS), sorted(store_cases.ID))


class Theorems(test_memory.Theorems):
    FILES = ("MemorySim", "MemoryFlow", "MemoryAlias", "MemoryStore", "MemoryVector")


class Verifier(unittest.TestCase):
    TABLE = store_cases

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_the_snapshots_are_valid_mir(self):
        """The machine verifier accepts both sides of each pair. An older llc needs the explicit property."""
        with tempfile.TemporaryDirectory() as tmp:
            def verify(text):
                path = Path(tmp) / "input.mir"
                path.write_text(text)
                return subprocess.run([fx.LLC, "-run-pass=none", "-verify-machineinstrs", "-o", os.devnull, path],
                                      capture_output=True, text=True)
            for side in (0, 1):
                text = store_cases.module({n: c[side] for n, c in self.TABLE.build().items()})
                run = verify(text)
                self.assertEqual(run.returncode, 0, run.stderr[:3000])
            run = verify(re.sub(r"(?m)^    liveins: .*\n", "", text))
            self.assertNotEqual(run.returncode, 0)
            self.assertIn("undefined physical register", run.stderr)


if __name__ == "__main__":
    unittest.main()
