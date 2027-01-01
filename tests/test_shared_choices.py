"""One MIR instruction selects one value for each register without a value.

`Production` runs the pairs of shared_choice_cases.py
through `gmir diff` and strict replay. `Forgery` makes the evidence of the earlier model, in which each graph instruction
selected its own value, and strict replay must reject it.
"""
from pathlib import Path
import unittest

import region_fixtures as fx
import legal_mir
import legal_pairs
import native_report
import shared_choice_cases
import test_flags
from shared_choice_cases import OPEN, PROVED, REFUSED, REFUTED
from test_choice_production import run_texts
from test_flags import AXIOMS

# The pairs that the earlier model refuted wrongly. Its proof of the others was correct, or it had none.
WRONG = ("select_false_arm_same", "select_true_arm_same", "uadde_carry_same")


@fx.real_library_check
class Production(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    CASES = shared_choice_cases
    SHARDS = 4

    def test_verdicts_and_strict_replay(self):
        self.assertEqual(set(self.rows), set(self.cases))
        for name, (_, _, want) in self.cases.items():
            with self.subTest(name):
                row, again = self.rows[name], self.replays[name]
                function = row.get("function") or {}
                self.assertEqual((again["status"], again["claim"]["status"]), ("ACCEPTED", row["status"]))
                if want in (OPEN, REFUSED) or name in self.gaps:
                    self.assertNotIn(row["status"], (PROVED, REFUTED))
                    self.assertNotIn(function.get("status"), (PROVED, REFUTED))
                    self.assertFalse(again.get("function"))
                else:
                    self.assertEqual((row["status"], row["scope"]), (want, "Function"), row)
                    self.assertEqual((function["status"], again["function"]["status"]), (want, want))
                    self.assertEqual(function["axioms"], AXIOMS)


@fx.real_library_check
class Phis(unittest.TestCase):
    @unittest.skipUnless(fx.LLC, "set GMIR_LLC to run MachineVerifier")
    def test_two_phis_of_one_undefined_value(self):
        """F27-112. Each operand of a G_PHI is one use, so the two results can be different. The XOR is then not zero."""
        def diamond(result):
            lines = fx.number([
                "bb.0:", "successors: %bb.1, %bb.2", "liveins: $vgpr0",
                "%i:_(i32) = COPY $vgpr0", "%u:_(i32) = G_IMPLICIT_DEF",
                "%c:_(i1) = G_ICMP intpred(ult), %i(i32), #4", "G_BRCOND %c(i1), %bb.2", "G_BR %bb.1",
                "bb.1:", "successors: %bb.3", "G_BR %bb.3", "bb.2:", "successors: %bb.3", "G_BR %bb.3",
                "bb.3:", "%a:_(i32) = G_PHI %u(i32), %bb.1, %u(i32), %bb.2",
                "%b:_(i32) = G_PHI %u(i32), %bb.1, %u(i32), %bb.2",
                f"%r:_(i32) = {result}", "$vgpr0 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr0"])
            text = fx.module({"f": lines})
            self.assertIsNone(legal_mir.errors(fx.LLC, text))
            return text

        zero, xor = diamond("G_CONSTANT i32 0"), diamond("G_XOR %a, %b")
        with test_flags.slot(), test_flags.tempfile.TemporaryDirectory() as tmp:
            for name, sides, want in (("new", (zero, xor), REFUTED), ("old", (xor, zero), OPEN)):
                with self.subTest(side=name):
                    rows, (manifest,) = run_texts(Path(tmp) / name, sides)
                    self.assertEqual(manifest["status"], "ACCEPTED")
                    if want == REFUTED:
                        self.assertEqual((rows["f"]["status"], manifest["function"]["status"]), (REFUTED, REFUTED))
                        continue
                    self.assertIn(rows["f"]["status"], native_report.OPEN)
                    self.assertTrue(rows["f"]["reason"])
                    self.assertIsNone(manifest["function"])


@fx.real_library_check
class Forgery(unittest.TestCase):
    """The earlier model gave each graph instruction its own value. Its counterexamples pass the kernel, about another program."""

    @classmethod
    def setUpClass(cls):
        cls.enterClassContext(test_flags.slot())
        cls.root = Path(cls.enterClassContext(test_flags.tempfile.TemporaryDirectory()))
        cls.cases = {n: x for n, x in shared_choice_cases.build().items() if n in WRONG}
        cls.texts = [legal_pairs.text({n: x[k] for n, x in cls.cases.items()}) for k in (0, 1)]

    def test_the_present_model_has_no_verdict(self):
        rows, _ = run_texts(self.root / "now", self.texts)
        self.assertEqual({n for n, r in rows.items() if r["status"] in (PROVED, REFUTED)}, set())
        self.assertEqual(set(rows), set(WRONG))


if __name__ == "__main__":
    unittest.main()
