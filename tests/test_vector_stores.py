"""Stores of fixed-length vectors in the function theorem (28C04, 28A13 to 28A15).

The production classes run the pairs of vector_store_cases.py through `gmir diff` and strict replay, and compare each verdict
with byte_model.py. The importer writes a vector store as plain accesses (region_memory.py). `Kernel` compares these instructions
with `MemoryEffect.vector` in GMIR/MemoryVector.lean, about which `MemoryEffect.vector_store_runs` is the theorem.
"""
import json
import unittest

import form_cases
import region_memory
import test_memory
import test_memory_forms
import vector_store_cases
from byte_model import ModelPairs, run, select


class Layout(ModelPairs, unittest.TestCase):
    """28C04: layout, neighbours, poison and alignment."""
    TABLE, IDS = vector_store_cases, ("28C04",)

    def test_the_counterexamples_show_the_reason(self):
        for name in ("swapped", "neighbour", "poison_made", "split_missing"):
            self.assertTrue(self.witness(name)[1]["probes"], name)
        self.assertEqual(self.rows["align_stronger"]["function"]["ends"], dict(old="returns", new="undefined"))
        inputs, _ = self.witness("align_stronger")
        self.assertEqual(inputs["$vgpr0_vgpr1"] % 8, 4)

    def test_only_the_next_bytes_are_different(self):
        """The larger vector has the same lanes 0 and 1."""
        inputs, memory = self.witness("neighbour")
        changed = self.changed_bytes("neighbour", run)
        self.assertTrue(changed and {a - inputs["$vgpr0_vgpr1"] for _, a in changed} <= {2, 3}, memory)

    def test_a_smaller_effect_is_rejected(self):
        """28A14: the range, the alignment and each lane of the vector store are a part of the evidence."""
        def gone(d, row):
            d["instrs"].remove(row)
            for b in d["blocks"]:
                b["instrs"] = [x for x in b["instrs"] if x != row["id"]]

        def smaller(d, row):
            row["opKey"] = row["opKey"].replace("x s32>)", "x s16>)")

        def weaker(d, row):
            row["opKey"] = row["opKey"].replace("x s32>)", "x s32>), align 1")

        def shorter(d, row):
            del row["reads"][1]

        def dropped(d, row):
            row["effects"] = None
        for change in (gone, smaller, weaker, shorter, dropped):
            def changed(d):
                before = json.dumps(d)
                change(d, next(x for x in d["instrs"] if region_memory.is_access(x)))
                self.assertNotEqual(json.dumps(d), before)
            changed.__name__ = change.__name__
            self.rejected("merged", "graph.new.json", changed, "graph.")

    def test_a_swapped_lane_in_the_evidence_is_rejected(self):
        def swap(d):
            reads = next(x for x in d["instrs"] if region_memory.is_access(x))["reads"]
            reads[0], reads[1] = reads[1], reads[0]
        self.rejected("merged", "graph.new.json", swap, "graph.")


class Effects(ModelPairs, unittest.TestCase):
    """28A14: a new vector store, and each form without a model."""
    TABLE, IDS = vector_store_cases, ("28A14.store",)
    # LLVM requires exactly one MMO for a generic store. Exercise the negative importer cases separately.
    ILLEGAL = ("gap_two", "gap_two_new")
    REASON = dict(volatile="volatile-effect", atomic="atomic-effect", nontemporal="unmodeled-memory-attribute",
                  two="multiple-memory-operands")

    def test_each_gap_has_a_name(self):
        gaps = {n for n in self.all[0] if n.startswith("gap_") and not n.startswith("gap_odd_alignment")}
        self.assertEqual({self.all[1][n]["status"] for n in gaps}, {"UNSUPPORTED"})
        self.reasons({f"gap_{n}{s}": self.REASON.get(n, "") for n in {x[4:].removesuffix("_new") for x in gaps} for s in ("", "_new")})

    def test_the_new_bytes_are_the_reason(self):
        for name in ("new_store", "new_range"):
            inputs, memory = self.witness(name)
            self.assertEqual(self.rows[name]["function"]["ends"], dict(old="returns", new="returns"), name)
            first = 0 if name == "new_store" else 4
            changed = self.changed_bytes(name, run)
            self.assertTrue(changed and {a - inputs["$vgpr0_vgpr1"] for _, a in changed} <= set(range(first, 8)), memory)


class Reader(unittest.TestCase):
    """The importer. No Lean."""

    def accesses(self, text, framed=False):
        lines = form_cases.lines(vector_store_cases.expand(text), "%x", "i32", framed)
        graphs, made = test_memory.documents("f", lines, lines)
        return [x[1] for x in region_memory.programs(graphs, made)[0]["old"].blocks[0][0] if x[0] == "access"]

    def test_the_accesses_of_a_vector_store(self):
        rows = self.accesses("%b = trunc i16 %x\n%v = vec 3 i16 %b, %b, %b\nvstore 3 i16 %v, %p, align 4")
        self.assertEqual([(x["kind"], x["size"], x["align"], x["w"]) for x in rows],
                         [("store", 2, 4, 16), ("store", 2, 2, 16), ("store", 2, 4, 16), ("load", 6, 4, 48)])

    def test_a_vector_store_to_a_frame_object(self):
        rows = self.accesses("%v = vec 2 i32 %x, %x\nvstore 2 i32 %v, %s, align 4", True)
        self.assertEqual([(x["kind"], x["place"][0], x["size"]) for x in rows], [("store", "frame", 4), ("store", "frame", 4), ("load", "frame", 8)])

    def test_the_largest_range(self):
        wide = "%b = trunc i8 %x\n%v = vec {0} i8 " + ", ".join(["%b"] * 64) + "\nvstore {0} i8 %v, %p"
        self.assertEqual(self.accesses(wide.format(64))[-1]["size"], 64)
        # 64 lanes of 32 bits are 2048 bits. region_vector.py reads no vector with more lanes.
        big = f"%v = vec 64 i32 {', '.join(['%x'] * 64)}\nvstore 64 i32 %v, %p"
        self.assertEqual(self.accesses(big)[-1]["size"], 256)

    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(select(vector_store_cases, vector_store_cases.ID)), set(vector_store_cases.build()))
        self.assertEqual({*Layout.IDS, *Effects.IDS}, set(vector_store_cases.ID))


class Kernel(unittest.TestCase):
    def test_the_program_is_the_list_of_the_theorem(self):
        body = []
        for n, w, place, more in ((2, 32, "%p", ""), (3, 16, "%p", ", align 4"), (4, 8, "%l", ""), (2, 32, "%s", ", align 4")):
            text = f"%b = trunc i{w} %x\n" if w < 32 else ""
            value = "%b" if w < 32 else "%x"
            text += f"%v = vec {n} i{w} {', '.join([value] * n)}\nvstore {n} i{w} %v, {place}{more}"
            lines = form_cases.lines(vector_store_cases.expand(text), "%x", "i32", place == "%s")
            graphs, made = test_memory.documents("f", lines, lines)
            # Only the new side can have the list without the load of the complete range.
            body += map(test_memory_forms.vector_list, region_memory.programs(graphs, made)[0].values())
        test_memory.Theorems().lean("\n".join(body))


class Theorems(test_memory.Theorems):
    FILES = ("MemoryVector", "MemoryForms", "MemoryStore", "MemorySim")


if __name__ == "__main__":
    unittest.main()
