"""Floating-point values in sequential memory (Phase 2.9, D2: 29D05 to 29D08).

`Model` compares each expected result with the independent interpreter of tests/float_text_model.py: it reads a fused access
directly, and does not know the expansion of region_float_access.py. `Import` tests the reader. `Production` checks legality,
`Replay` uses `gmir diff` and strict replay, and `Tampering` checks changed evidence. `Lean` checks tests/RegionFloatMemory.lean.
"""
import hashlib
import json
from pathlib import Path
import shutil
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

    def state(self, name, old):
        # Two distinct half words expose a moved load. The first is a negative signaling NaN.
        source = 0x1002 if name in ("align_raised", "load_raises_align") else 0x1000
        dest = 0x2002 if name == "store_raises_align" else 0x2000
        size = 2 if name in ("wide_load", "load_reads_more") else 8
        memory = dict(enumerate(bytes.fromhex("01 fc 00 3c 00 00 00 00")[:size], source))
        memory.update(enumerate([0xaa] * 8, dest))
        value = {"store_truncates_f16": 0x3F803000, "store_truncates_bf16": 0x3F80C000,
                 "joint_two_choices": 0x7FC00000, "joint_one_choice": 0x7FC00000,
                 "joint_zero": 0, "joint_zero_memory": 0}.get(name, 0x3F800000)
        inputs = {"$vgpr0": value, "$vgpr0_vgpr1": 0x3FF0020008000000,
                  "$vgpr2_vgpr3": source, "$vgpr4_vgpr5": dest}
        return inputs, tuple(memory.items()), dict.fromkeys(memory, 2)

    def test_access_modes(self):
        """The exact normal 1 needs no rounding or flush in any of the five pairs of formats."""
        import struct
        ones = {"f16": struct.pack("<e", 1), "bf16": bytes.fromhex("803f"), "f32": struct.pack("<f", 1),
                "f64": struct.pack("<d", 1)}
        rights = {base + k: 2 for base in (0x1000, 0x2000) for k in range(8)}
        for name, (old, new, want, _) in cases.ENVIRONMENT.items():
            if want:
                ty, narrow = name.split("_")[-2:]
                word = int.from_bytes(ones[ty], "little")
                inputs = {cases.PLACE[ty]: word, "$vgpr2_vgpr3": 0x1000, "$vgpr4_vgpr5": 0x2000}
                bits = ones[narrow]
            else:
                # 0x8001 gives -2^-24 or -0 under preservesign. Neither is +0.
                inputs, bits = {"$vgpr2_vgpr3": 0x1000}, bytes.fromhex("0180")
                import float_model
                self.assertEqual(set(float_model.convert("f16", "f32", 0x8001,
                                     float_model.target_for("preservesign, float: ieee"))), {0x80000000})
            memory = {**dict.fromkeys(rights, 0xaa), **dict(enumerate(bits, 0x1000))}
            self.assertEqual(float_text_model.refines(old, new, inputs, memory, rights), want, name)

    def test_equal_registers_do_not_hide_the_memory(self):
        """29D07 and 29D08: the returned registers agree in each result, and a byte does not. Then the other way."""
        rights = dict((0x2000 + k, 2) for k in range(8))
        cells = tuple((0x2000 + k, 0) for k in range(8))
        for name, value, part in (("store_rounds_twice", 0x3FF0020008000000, 1), ("joint_zero_memory", 0, 1), ("joint_zero", 0, 0)):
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

    def test_a_raised_alignment(self):
        """29D06 and 29D07: at an address with the stated alignment only, the source is defined and the target is not."""
        rights = dict((a + k, 2) for a in (0x1002, 0x2002) for k in range(4))
        state = dict([("$vgpr0", 0x3F800000), ("$vgpr2_vgpr3", 0x1002), ("$vgpr4_vgpr5", 0x2002)]), tuple((a, 0) for a in rights), rights
        for name in ("align_raised", "load_raises_align", "store_raises_align"):
            old, new, _ = {**cases.BITS, **cases.CHOICES}[name]
            self.assertNotIn("undefined", float_text_model.outcomes(old, *state), name)
            self.assertEqual(float_text_model.outcomes(new, *state), set(["undefined"]), name)

    def test_truncation_is_not_rounding(self):
        """29D07: for the inputs of the two theorems only the first byte differs. For an exact value the two sides agree."""
        rights = dict((0x2000 + k, 2) for k in range(4))
        cells = tuple((0x2000 + k, 0) for k in range(4))
        for name, x, want in (("store_truncates_f16", 0x3F803000, (2, 1)), ("store_truncates_bf16", 0x3F80C000, (0x81, 0x80)),
                              ("store_truncates_f16", 0x3F800000, None), ("store_truncates_bf16", 0x3F800000, None)):
            old, new, _ = cases.CHOICES[name]
            (a,), (b,) = (float_text_model.outcomes(f, dict([("$vgpr0", x), ("$vgpr4_vgpr5", 0x2000)]), cells, rights) for f in (old, new))
            self.assertEqual(a[0], b[0])
            self.assertEqual([(k, m, n) for (k, m), (_, n) in zip(a[1], b[1]) if m != n], [(0x2000, *want)] if want else [], name)

    def test_the_open_pairs_are_correct(self):
        for name, (old, new) in cases.OPEN.items():
            self.assertTrue(float_text_model.refines(old, new, *self.state(name, old)), name)


class Import(unittest.TestCase):
    def test_gaps(self):
        for name, (lines, reason) in cases.GAPS.items():
            with self.subTest(name=name), self.assertRaisesRegex(Unsupported, reason):
                programs(lines, lines)

    def test_the_mode_must_agree_with_machine_function_info(self):
        text = fx.module({"f": cases.TWO_STEPS[0]})
        changed = text.replace("attributes #0 = { ", "attributes #0 = { denormal_fpenv(float: preservesign) ")
        with self.assertRaisesRegex(Unsupported, "fp-environment-mismatch"):
            pair_of([changed, changed], "f")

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

    def test_machine_verifier(self):
        self.legal()

    def test_no_verdict_for_a_gap(self):
        self.undecided(cases.copied("i32"))


# Strict replay of each pair that `Production` decides. `Ledger` in tests/test_float_vectors.py tests that none is missing.
@real_library_check
class Replay0(float_pairs.Pairs, unittest.TestCase):
    CASES, PART = cases, (0, 2)

    def test_strict_replay(self):
        self.replayed(*self.PART)


@real_library_check
class Replay1(float_pairs.Pairs, unittest.TestCase):
    CASES, PART = cases, (1, 2)

    def test_strict_replay(self):
        self.replayed(*self.PART)


@real_library_check
class Tampering(float_pairs.Pairs, unittest.TestCase):
    CASES = cases

    def test_another_memory_type_is_rejected(self):
        """Evidence for one access does not decide a function whose access has another format, size or alignment.

        The graph records the bits of an access, and the snapshot records its format. So the test changes each of them, and
        computes each digest again.
        """
        pairs = {"copy_neg_f16": cases.BITS["copy_neg_f16"]}

        def graph(before, after):
            def change(path):
                file = path / "graph.old.json"
                data = file.read_bytes()
                self.assertEqual(data.count(before), 1, before)
                file.write_bytes(data.replace(before, after))
            return change

        def snapshot(before, after):
            def change(path):
                capture = json.loads((path / "capture.json").read_bytes())
                store = path.parents[1] / "snapshots"
                data = (store / capture["snapshots"]["base.before"]["sha256"]).read_bytes()
                self.assertIn(before, data)
                data = data.replace(before, after)
                name = hashlib.sha256(data).hexdigest()
                (store / name).write_bytes(data)
                edit(path, "capture.json", lambda d: d["snapshots"].update({"base.before": {"sha256": name}}))
            return change

        changes = {
            "graph size": graph(b"(load (s16)", b"(load (s8)"),
            "graph alignment": graph(b"(load (s16)", b"(load (s16), align 1"),
            "snapshot format": snapshot(b"f16", b"bf16"),
            "snapshot address": snapshot(b"G_LOAD %90", b"G_LOAD %91"),
            "snapshot alignment": snapshot(b"(load (f16)", b"(load (f16), align 1")}
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            self.verdicts(self.report(d, pairs), pairs)
            for name, change in changes.items():
                with self.subTest(change=name):
                    copy = d / name.replace(" ", "-")
                    shutil.copytree(d / "out", copy)
                    path, = (copy / "evidence").iterdir()
                    change(path)
                    reseal(path)
                    again = gmir("replay", "--evidence", copy, "--strict")
                    self.assertNotEqual(again.returncode, 0, again.stdout)
                    self.assertNotIn('"status": "ACCEPTED"', again.stdout)
                    # The rejection is about the graph of the old side, and not about a digest or a crash.
                    self.assertIn("graph.old.json", again.stdout + again.stderr)

    def test_joint_certificate(self):
        """The two different NaNs are essential. A common default choice cannot refute forwarding."""
        pairs = {n: cases.CHOICES[n] for n in ("joint_two_choices", "joint_forward")}
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            rows = self.report(d, pairs)
            self.verdicts(rows, pairs)
            for name, change, file in (
                ("joint_two_choices", lambda doc: doc["memory"].update(probes=[]), "refutation.json"),
                ("joint_two_choices", lambda doc: doc["memory"].update(coins=[
                    [0] * len(row) for row in doc["memory"]["coins"]]), "refutation.json"),
                ("joint_forward", lambda doc: next(s for s in doc["blocks"][0]["steps"] if "fp" in s)["fp"].update(
                    rule="extend"), "memory.json")):
                with self.subTest(name=name, file=file):
                    copy = d / ("changed" + str(len(list(d.iterdir()))))
                    shutil.copytree(d / "out", copy)
                    path, = (copy / "evidence").glob("*-" + name)
                    self.assertEqual(json.loads((path / "contract.json").read_text())["memory"]["interference"], "no-other-agent")
                    edit(path, file, change)
                    reseal(path)
                    replay = gmir("replay", "--evidence", copy, "--strict")
                    self.assertNotEqual(replay.returncode, 0, replay.stdout)
                    self.assertNotIn("Traceback", replay.stdout + replay.stderr)
                    self.assertNotIn('"status": "ACCEPTED"', replay.stdout)

    def test_changed_evidence_is_rejected(self):
        """The contract states what an observer sees and names the interference assumption."""
        pairs = dict((n, cases.BITS[n]) for n in ("copy_neg_f16",))
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            self.verdicts(self.report(d, pairs), pairs)
            path, = (d / "out/evidence").iterdir()
            contract = json.loads((path / "contract.json").read_bytes())
            self.assertEqual(contract["memory"]["interference"], "no-other-agent")

            def narrower(doc):
                doc["memory"]["observed"] = "nothing"
            edit(path, "contract.json", narrower)
            reseal(path)
            again = gmir("replay", "--evidence", d / "out", "--strict")
            self.assertNotEqual(again.returncode, 0, again.stdout)
            self.assertNotIn('"status": "ACCEPTED"', again.stdout)


class Lean(float_pairs.Theorems, unittest.TestCase):
    FILE, SPACE, CASES = "tests/RegionFloatMemory.lean", "RegionFloatMemoryTest", cases
    programs = staticmethod(programs)


if __name__ == "__main__":
    unittest.main()
