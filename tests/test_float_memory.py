"""Floating-point values in sequential memory (Phase 2.9, D2: 29D05 to 29D08).

`Production` checks legality, `Replay` uses `gmir diff` and strict replay, and `Tampering` checks changed evidence. `Lean`
checks tests/RegionFloatMemory.lean.
"""
from pathlib import Path
import tempfile
import unittest

import float_memory_cases as cases
import float_pairs
import native_report
from gmir_cli import gmir
if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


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
            for name in pairs.keys() - cases.LIMITS.keys():
                self.assertEqual(rows[name]["memory"]["interference"], "no-other-agent")
            # `verdicts` fails if a known limit gets a verdict. With a counterexample, the check of the changed evidence below runs again.
            if rows["joint_two_choices"]["status"] != "REFUTED":
                self.assertIn("joint_two_choices", cases.LIMITS)
                return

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
