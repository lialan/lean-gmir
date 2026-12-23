"""Stores of fixed-length vectors in the function theorem (28C04, 28A13 to 28A15).

The production classes run the pairs of vector_store_cases.py through `gmir diff` and strict replay, and compare each verdict
with byte_model.py. The importer writes a vector store as plain stores (region_load.py). `Kernel` compares these instructions
with `VectorLoad.store` in GMIR/MemoryLanes.lean, about which `VectorLoad.store_runs` is the theorem.
"""
import json
import unittest

import form_cases
import region_load
import region_memory
import region_program
import test_memory
import vector_store_cases
from byte_model import ModelPairs, select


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
        self.assertTrue({a - inputs["$vgpr0_vgpr1"] for _, a in memory["probes"]} <= {2, 3}, memory)

    def test_a_smaller_effect_is_rejected(self):
        """28A14: each access of the vector store is a part of the evidence, also the one of the complete range."""
        def gone(d, row):
            d["instrs"].remove(row)
            for b in d["blocks"]:
                b["instrs"] = [x for x in b["instrs"] if x != row["id"]]

        def smaller(d, row):
            row["opKey"] = row["opKey"].replace("(s64)", "(s32)").replace("(s32)", "(s16)")

        def weaker(d, row):
            row["opKey"] = row["opKey"].replace("align 8", "align 1").replace("align 4", "align 1")

        def dropped(d, row):
            row["effects"] = None
        for part in ("!all", "!1"):
            for change in (gone, smaller, weaker, dropped):
                self.rejected("merged", "graph.new.json", lambda d: change(d, next(
                    x for x in d["instrs"] if x["id"].endswith(part))), "graph.")

    def test_a_swapped_lane_in_the_evidence_is_rejected(self):
        def swap(d):
            one, two = (next(x for x in d["instrs"] if x["id"].endswith(k)) for k in ("!0", "!1"))
            one["reads"][0], two["reads"][0] = two["reads"][0], one["reads"][0]
        self.rejected("merged", "graph.new.json", swap, "graph.")


class Effects(ModelPairs, unittest.TestCase):
    """28A14: a new vector store, and each form without a model."""
    TABLE, IDS = vector_store_cases, ("28A14.store",)
    REASON = dict(volatile="volatile-effect", atomic="atomic-effect", nontemporal="unmodeled-memory-attribute",
                  two="multiple-memory-operands")

    def test_each_gap_has_a_name(self):
        gaps = {n for n in self.all[0] if n.startswith("gap_")}
        self.assertEqual({self.all[1][n]["status"] for n in gaps}, {"UNSUPPORTED"})
        self.reasons({f"gap_{n}{s}": self.REASON.get(n, "") for n in {x[4:].removesuffix("_new") for x in gaps} for s in ("", "_new")})

    def test_the_new_bytes_are_the_reason(self):
        for name in ("new_store", "new_range"):
            inputs, memory = self.witness(name)
            self.assertEqual(self.rows[name]["function"]["ends"], dict(old="returns", new="returns"), name)
            first = 0 if name == "new_store" else 4
            self.assertTrue({a - inputs["$vgpr0_vgpr1"] for _, a in memory["probes"]} <= set(range(first, 8)), memory)


class Reader(unittest.TestCase):
    """The importer. No Lean."""

    def accesses(self, text):
        lines = form_cases.lines(vector_store_cases.expand(text), "%x", "i32", False)
        graphs, made = test_memory.documents("f", lines, lines)
        return [x[1] for x in region_memory.programs(graphs, made)[0]["old"].blocks[0][0] if x[0] == "access"]

    def test_the_accesses_of_a_vector_store(self):
        rows = self.accesses("%b = trunc i16 %x\n%v = vec 3 i16 %b, %b, %b\nvstore 3 i16 %v, %p, align 4")
        self.assertEqual([(x["kind"], x["size"], x["align"], x["w"]) for x in rows],
                         [("store", 6, 4, 48), ("store", 2, 4, 16), ("store", 2, 2, 16), ("store", 2, 4, 16)])

    def test_the_largest_range(self):
        wide = "%b = trunc i8 %x\n%v = vec {0} i8 " + ", ".join(["%b"] * 64) + "\nvstore {0} i8 %v, %p"
        self.assertEqual(self.accesses(wide.format(64))[0]["size"], 64)
        # 64 lanes of 32 bits are 2048 bits.
        big = f"%v = vec 64 i32 {', '.join(['%x'] * 64)}\nvstore 64 i32 %v, %p"
        with self.assertRaises(region_program.Unsupported):
            self.accesses(big)
        self.assertEqual(region_load.MAX_BITS, 1024)

    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(select(vector_store_cases, vector_store_cases.ID)), set(vector_store_cases.build()))
        self.assertEqual({*Layout.IDS, *Effects.IDS}, set(vector_store_cases.ID))


class Kernel(unittest.TestCase):
    def test_the_program_is_the_list_of_the_theorem(self):
        # The number of the defining instruction (`origin`) has no effect on a run.
        body = ["def bare : MemoryInst → MemoryInst | .access e => .access { e with origin := 0 } | i => i"]
        for n, w, place, more in ((2, 32, "%p", ""), (3, 16, "%p", ", align 4"), (4, 8, "%l", "")):
            text = f"%b = trunc i{w} %x\n" if w < 32 else ""
            value = "%b" if w < 32 else "%x"
            text += f"%v = vec {n} i{w} {', '.join([value] * n)}\nvstore {n} i{w} %v, {place}{more}"
            lines = form_cases.lines(vector_store_cases.expand(text), "%x", "i32", False)
            graphs, made = test_memory.documents("f", lines, lines)
            rows = region_memory.programs(graphs, made)[0]["old"].blocks[0][0]
            k = next(k for k, x in enumerate(rows) if x[0] == "access")
            part = rows[k - 1:k + 2 + 3 * (n - 1)]
            (_, zero, _), (_, whole), (_, e), *rest = part
            self.assertEqual((whole["reg"], whole["size"]), (zero, n * w // 8))
            lanes = [f"(0, 0, {e['reg']})"]
            for a, b, (_, c) in zip(*[iter(rest)] * 3):
                lanes.append(f"({a[1]}, {b[1]}, {c['reg']})")
            shown = ", ".join(f".access {region_memory.lean_effect(dict(x[1], origin=0))}" if x[0] == "access" else
                              f".pure (.det {region_program.lean_inst(x)})" for x in part)
            body.append(f"example : (VectorLoad.store {{ lane := {{ kind := .store, place := .space {e['place'][1]}, aw := {e['aw']}, "
                        f"addr := {e['addr']}, size := {e['size']}, align := {whole['align']}, w := {e['w']}, reg := 0 }}, all := {zero}, "
                        f"lanes := [{', '.join(lanes)}] }}).map bare = [{shown}] := by rfl")
        test_memory.Theorems().lean("\n".join(body))


class Theorems(test_memory.Theorems):
    FILES = ("MemoryLanes", "MemoryForms", "MemoryStore", "MemorySim")


if __name__ == "__main__":
    unittest.main()
