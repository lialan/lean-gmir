"""Floating-point values in sequential memory (Phase 2.9, D2: 29D05 to 29D08).

`Model` compares each expected result with the independent interpreter of tests/float_text_model.py: it reads a fused access
directly, and does not know the expansion of region_float_access.py. `Import` tests the reader. `Production` uses `gmir diff`,
strict replay and changed evidence. `Lean` checks tests/RegionFloatMemory.lean.
"""
import json
from pathlib import Path
import tempfile
import unittest

import float_memory_cases as cases
import float_text_model
import float_pairs
import region_fixtures as fx
import region_float_access
import region_memory
from mir import Invalid
from region_float import Unsupported
from region_float_memory import pair_of
from region_replay import project
from test_region_replay import edit, reseal
from test_regions import gmir
if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


def programs(old, new):
    return pair_of([fx.module({"f": x}) for x in (old, new)], "f")[0]


def effects(lines):
    """The accesses that the production path reads: (kind, bytes, alignment)."""
    graph = project(fx.module({"f": lines}), "f", "old")[2].doc
    return [(e["kind"], e["size"], e["align"]) for e in region_memory.effects(graph).values()]


class Model(float_pairs.Model, unittest.TestCase):
    CASES = cases

    def points(self, lines, rng):
        return float_text_model.states(lines, rng, self.COUNT)

    def test_equal_registers_do_not_hide_the_memory(self):
        """29D07 and 29D08: the returned registers agree in each result, and a byte does not. Then the other way."""
        rights = dict((0x2000 + k, 2) for k in range(8))
        cells = tuple((0x2000 + k, 0) for k in range(8))
        for name, value, part in (("store_rounds_twice", 0x3FF0020000400000, 1), ("joint_zero_memory", 0, 1), ("joint_zero", 0, 0)):
            old, new, _ = cases.CHOICES[name]
            place = "$vgpr0_vgpr1" if name == "store_rounds_twice" else "$vgpr0"
            state = dict([(place, value), ("$vgpr4_vgpr5", 0x2000)]), cells, rights
            a, b = (next(iter(float_text_model.outcomes(x, *state))) for x in (old, new))
            self.assertNotEqual(a[part], b[part], name)
            self.assertEqual(a[1 - part], b[1 - part], name)

    def test_a_wide_store_changes_the_adjacent_bytes(self):
        """29D07: with writable bytes behind the value, the wide store is defined and changes them."""
        rights = dict((0x2000 + k, 2) for k in range(8))
        cells = tuple((0x2000 + k, 0xAA) for k in range(8))
        state = dict([("$vgpr0", 0x3F800000), ("$vgpr4_vgpr5", 0x2000)]), cells, rights
        old, new, _ = cases.CHOICES["store_writes_more"]
        (a,), (b,) = (float_text_model.outcomes(x, *state) for x in (old, new))
        self.assertEqual([k - 0x2000 for (k, x), (_, y) in zip(a[1], b[1]) if x != y], [2, 3])

    def test_the_open_pairs_are_correct(self):
        import random
        for name, (old, new) in cases.OPEN.items():
            self.assertTrue(all(float_text_model.refines(old, new, *s) for s in float_text_model.states(old, random.Random(4), self.COUNT)), name)


class Import(unittest.TestCase):
    def test_gaps(self):
        for name, (lines, reason) in cases.GAPS.items():
            with self.subTest(name=name), self.assertRaisesRegex(Unsupported, reason):
                programs(lines, lines)

    def test_invalid_forms(self):
        for name, lines in cases.INVALID.items():
            with self.subTest(name=name), self.assertRaisesRegex(Invalid, "narrower memory type"):
                programs(lines, lines)

    def test_a_fused_access_has_the_bytes_and_the_alignment_of_the_narrow_one(self):
        """29D06 and 29D07."""
        for align, want in (("", 2), (", align 1", 1), (", align 8", 8)):
            load = [cases.P, cases.load("%1", "f32", "f16", op="G_FPEXTLOAD", align=align), "$vgpr0 = COPY %1(f32)"]
            store = [cases.Q, "%0:_(f32) = COPY $vgpr0", cases.store("%0", "f32", "f16", op="G_FPTRUNCSTORE", align=align)]
            self.assertEqual((effects(load), effects(store)), ([("load", 2, want)], [("store", 2, want)]))

    def test_the_text_of_the_memory_operand_stays(self):
        """Each attribute and each flag that region_memory.py refuses is still there after the expansion."""
        for text in ("volatile load (f16)", "load monotonic (f16)", "load (f16) from %ir.p", "load (f16), !tbaa !1"):
            line = f"%1:_(f32) = G_FPEXTLOAD %90(p1) :: ({text}, addrspace 1)"
            graph = project(fx.module({"f": [cases.P, line, "$vgpr0 = COPY %1(f32)"]}), "f", "old")[2].doc
            keys = [i["opKey"] for i in graph["instrs"] if " :: " in i["opKey"]]
            self.assertEqual(len(keys), 1, text)
            for word in text.replace("(f16)", "").split():
                if word != "load":
                    self.assertIn(word.strip(","), keys[0], text)

    def test_no_access_without_a_reader(self):
        """A document without a floating-point access does not change."""
        graph = project(fx.module({"f": cases.copied("i32")}), "f", "old")[2].doc
        self.assertIs(region_float_access.lower(graph), graph)


class Production(float_pairs.Pairs, unittest.TestCase):
    CASES = cases

    def test_verdicts_0(self):
        self.share(0, 2)

    def test_verdicts_1(self):
        self.share(1, 2)

    def test_no_verdict_for_a_choice_or_a_gap(self):
        self.undecided(cases.copied("i32"))


@real_library_check
class Replay(float_pairs.Pairs, unittest.TestCase):
    CASES = cases

    def test_strict_replay(self):
        self.replayed(("copy_f16_as_i16", "copy_v2f16_as_v2i16", "copy_neg_f16", "copy_quiets", "wide_load", "other_address", "joint_neg",
                       "joint_memory_sign", "joint_register_sign"))

    def test_changed_evidence_is_rejected(self):
        """The contract names the interference assumption, and evidence for one memory type does not decide another one."""
        pairs = dict((n, cases.BITS[n]) for n in ("copy_neg_f16",))
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            self.verdicts(self.report(d, pairs), pairs)
            path, = (d / "out/evidence").iterdir()
            contract = json.loads((path / "contract.json").read_bytes())
            self.assertEqual(contract["memory"]["interference"], "no-other-agent")

            def smaller(doc):
                doc["memory"]["observed"] = "nothing"
            edit(path, "contract.json", smaller)
            reseal(path)
            again = gmir("replay", "--evidence", d / "out", "--strict")
            self.assertNotEqual(again.returncode, 0, again.stdout)
            self.assertNotIn('"status": "ACCEPTED"', again.stdout)


class Lean(float_pairs.Theorems, unittest.TestCase):
    FILE, SPACE, CASES = "tests/RegionFloatMemory.lean", "RegionFloatMemoryTest", cases
    programs = staticmethod(programs)


if __name__ == "__main__":
    unittest.main()
