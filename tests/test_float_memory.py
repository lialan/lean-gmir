"""Floating-point values in sequential memory (Phase 2.9, D2: 29D05 to 29D08).

`Model` compares each expected result with the independent interpreter of tests/float_text_model.py: it reads a fused access
directly. `Production` checks legality, `Replay` uses `gmir diff` and strict replay, and `Tampering` checks changed evidence. `Lean`
checks tests/RegionFloatMemory.lean.
"""
from pathlib import Path
import tempfile
import unittest

import float_memory_cases as cases
import float_text_model
import float_pairs
import native_report
from test_regions import gmir
if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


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
        """Evidence for one access does not decide a function whose access has another size, alignment or address.

        The captured MIR has the access as text, and the binding has the access that the claim is about. The test changes each.
        """
        pairs = {"copy_neg_f16": cases.BITS["copy_neg_f16"]}
        changes = {
            "size": ("(load (f16)", "(load (s8)"),
            "alignment": ("(load (f16)", "(load (f16), align 1"),
            "address": ("G_LOAD %90", "G_LOAD %91")}
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            self.verdicts(self.report(d, pairs), pairs)
            for name, (before, after) in changes.items():
                with self.subTest(change=name):
                    copy = native_report.forged(d / "out", d / name, "input.mir", lambda text: text.replace(before, after))
                    code, _ = native_report.rejected(gmir("replay", "--evidence", copy, "--strict"))
                    self.assertEqual(code, "CAPTURE_MISMATCH")
            with self.subTest(change="binding"):
                binding = "binding-0.json"
                native_report.forged(d / "out", d / "binding", binding, lambda doc: doc.update(direction="old_refines_new"))
                self.assertEqual(native_report.rejected(gmir("replay", "--evidence", d / "binding", "--strict")),
                                 ("REPLAY_FAILED", "mismatched binding-0.json"))

    def test_joint_certificate(self):
        """The two different NaNs are essential, so a counterexample with one common choice is rejected."""
        pairs = {n: cases.CHOICES[n] for n in ("joint_two_choices", "joint_forward")}
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            rows = self.report(d, pairs)
            self.verdicts(rows, pairs)
            for row in rows.values():
                self.assertEqual(row["memory"]["interference"], "no-other-agent")

            def common(report):
                report["runs"][0]["functions"]["joint_two_choices"]["witness"][-1] = []
            native_report.forged(d / "out", d / "common", "report.json", common)
            native_report.rejected(gmir("replay", "--evidence", d / "common", "--strict"))

    def test_changed_evidence_is_rejected(self):
        """The report states the memory model and names the interference assumption."""
        pairs = {"copy_neg_f16": cases.BITS["copy_neg_f16"]}
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            row, = self.report(d, pairs).values()
            self.assertEqual(row["memory"]["interference"], "no-other-agent")

            def other(report):
                report["runs"][0]["functions"]["copy_neg_f16"]["memory"]["interference"] = "none"
            native_report.forged(d / "out", d / "other", "report.json", other)
            self.assertEqual(native_report.rejected(gmir("replay", "--evidence", d / "other", "--strict")), ("REPLAY_FAILED", "mismatched report.json"))


class Lean(float_pairs.Theorems, unittest.TestCase):
    FILE, SPACE, CASES = "tests/RegionFloatMemory.lean", "RegionFloatMemoryTest", cases


if __name__ == "__main__":
    unittest.main()
