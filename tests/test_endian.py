"""Byte order at the target, graph, verifier and witness boundaries."""
from pathlib import Path
import tempfile
import unittest

import region_fixtures as fx
import bulk_cases
import load_cases
import region_memory
import region_memory_search
import store_cases
import target
import test_memory
import test_memory_contract
import vector_ops_cases
from region_core.canon import RegionError
from test_region_report import replay


def big(text):
    return text.replace('datalayout = "e-', 'datalayout = "E-')


def narrow():
    wide = load_cases.lines("%a = load i32 %p\n%h = lshr i32 %a, 24\n%r = trunc i8 %h", ty="i8")
    short = load_cases.lines("%r = load i8 %p", ty="i8")
    return wide, short


class Order(unittest.TestCase):
    def test_single_order(self):
        for layout in ("", "m:e-p:64:64", "e-E", "E-e", "e-e", "E-E"):
            self.assertIsNone(target.byte_order(layout))
        self.assertIs(target.byte_order("m:e-E-p:64:64"), False)
        self.assertIs(target.byte_order("m:e-e-p:64:64"), True)

    def test_symbolic_bytes(self):
        from symbolic_bits import Circuit, bits, value
        from symbolic_float_memory import WholeMemory
        from symbolic_ops import Value

        class Entry:
            def __init__(self):
                self.c = Circuit()

            def cell(self, store, addr):
                return bits(8, value({1}, addr) - 255), 1, 1

        for size in (4, 17):
            for be in (False, True):
                ram = WholeMemory(Entry(), False)
                width = size * 8
                word = int.from_bytes(bytes(range(1, size + 1)), "big" if be else "little")
                e = dict(aw=64, addr=0, reg=1, size=size, align=1, w=width, place=("space", 0), big=be)
                regs = {(64, 0): Value(bits(64, 256))}
                self.assertEqual(ram.access(regs, dict(e, kind="load"), 1), 1)
                self.assertEqual(regs[width, 1], Value(bits(width, word)))
                self.assertEqual(ram.access(regs, dict(e, kind="store"), 1), 1)
                self.assertEqual({value({1}, a): value({1}, b.word) for _, a, _, b in ram.writes},
                                 {256 + i: i + 1 for i in range(size)})

    def test_explicit_flat_address_space(self):
        def arm(text):
            return big(text).replace("amdgcn-amd-amdhsa", "aarch64_be-unknown-linux-gnu").replace(
                "p1)", "p0)").replace(", addrspace 1", "")
        graphs, contract = test_memory.documents("f", *narrow(), text=arm)
        self.assertEqual(contract["memory"]["spaces"], [0])
        self.assertEqual([a["space"] for a in contract["memory"]["addressSpaces"]], [0])
        self.assertFalse(region_memory.interpretation("E", "aarch64_be"))
        self.assertFalse(region_memory.interpretation("E-p:32:32", "aarch64_be"))
        self.assertFalse(region_memory.interpretation("e-p:64:64", "aarch64_be"))
        self.assertTrue(region_memory_search.compose(graphs, contract))
        sides, _ = region_memory.programs(graphs, contract)
        for p in sides.values():
            self.assertTrue(p.big)
            self.assertTrue(all(e["big"] for block in p.stated() for e, _ in block))
            self.assertTrue(all(i["access"]["bigEndian"] for block in p.echo()["blocks"]
                                for i in block["insts"] if isinstance(i, dict) and "access" in i))
        for layout in ("little-endian", "unknown"):
            with self.assertRaises(RegionError):
                region_memory.programs(graphs, dict(contract, memory=dict(contract["memory"], layout=layout)))


@fx.real_library_check
class EndianReplay(unittest.TestCase):
    def test_big_endian_proofs_and_refutations(self):
        # Keep the same abstract physical copies and pointer widths as the
        # LE fixtures. This synthetic DataLayout tests semantics, not AMD hardware.
        cases = {n: v for n, v in load_cases.build().items() if n.startswith("endian_")}
        cases["high_prefix"] = narrow()
        cases["split_word"] = (load_cases.lines("%r = 19088743\nstore i32 %r, %p, align 1"),
                               load_cases.lines(load_cases.BYTES + "%r = 19088743"))
        bulk = bulk_cases.build()
        cases.update({n: bulk[n][:2] for n in ("copy_itself", "fill_word")})
        stores = store_cases.build()
        cases.update({n: stores[n] for n in ("overlay_any", "overlay_any_wrong")})
        cases.update({n: v for n, v in vector_ops_cases.build().items()
                      if n in ("c16_little_endian", "c16_big_endian", "c15_rotate_is_shuffle")})
        modules = [big(store_cases.module({n: p[k] for n, p in cases.items()})) for k in (0, 1)]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            rows, _ = test_memory_contract.diff(root, "big", modules)
            # The LE fixture called overlay_any_wrong changes the high-middle
            # byte, which is exactly the byte at offset one on BE.
            proved = {"copy_itself", "fill_word", "endian_big", "endian_high_byte", "high_prefix", "c16_big_endian",
                      "c15_rotate_is_shuffle", "split_word", "overlay_any_wrong"}
            self.assertEqual({n: r["status"] for n, r in rows.items()},
                             {n: "PROVED" if n in proved else "REFUTED" for n in cases})
            code, answer, error = replay(root / "big")
            self.assertEqual((code, answer and answer["status"]), (0, "ACCEPTED"), error)
