"""The stage of a snapshot: a function whose stage is wrong or not complete has no claim under `--semantic-profile gmir-v1`."""
from pathlib import Path
import tempfile
import unittest

import native_report
import region_fixtures as fx
from test_region_report import replay
from test_regions import RETURN, gmir


def setUpModule():
    fx.real_library_checks()


def pair(name):
    return [fx.module({name: [*fx.block("%r = " + op, "%r"), RETURN]}) for op in ("G_SUB %x, %y", "G_SUB %y, %x")]


class Profiles(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def compare(self, name, *changes):
        before, after = pair(name)
        for old, new in changes:
            self.assertEqual(after.count(old), 1, old)
            after = after.replace(old, new)
        files = [self.root / f"{name}.{side}.mir" for side in ("before", "after")]
        for file, text in zip(files, (before, after)):
            file.write_text(text)
        out = self.root / name
        return out, gmir("diff", *files, "--forward", "--semantic-profile", "gmir-v1", "--output", out)

    def test_stages_without_a_claim(self):
        for name, change, reason in (
                ("failed", ("failedISel:      false", "failedISel:      true"),
                 "the two sides have different machine function properties"),
                ("nonssa", ("isSSA:           true", "isSSA:           false"), "target or SSA transition")):
            with self.subTest(name):
                out, run = self.compare(name, change)
                summary = native_report.completed(run)["summary"]
                row, = native_report.functions(out).values()
                self.assertEqual((row["status"], row["reason"], row["function"]), ("UNSUPPORTED", reason, None))
                self.assertEqual([summary[k] for k in ("discovered", "unsupported", "attempted")], [1, 1, 0])

    def test_llvm_computes_a_missing_property(self):
        """The MIR parser of LLVM finds the property from the body, so the function has the stage of the other side."""
        out, run = self.compare("missing", ("isSSA:           true\n", ""))
        native_report.completed(run)
        row, = native_report.accepted(out, replay(out))
        self.assertEqual((row["claim"]["status"], row["function"]["status"]), ("REFUTED", "REFUTED"))

    def test_llvm_refuses_a_stage_that_the_body_contradicts(self):
        """Virtual registers without a bank or class, and generic instructions in a selected function."""
        legal = ("legalized:       false", "legalized:       true")
        bank = ("regBankSelected: false", "regBankSelected: true")
        selected = ("selected:        false", "selected:        true")
        for name, changes in (("conflicting", [bank]), ("unsupported", [selected]), ("selected", [legal, bank, selected])):
            with self.subTest(name):
                out, run = self.compare(name, *changes)
                self.assertEqual((run.returncode, run.stdout), (2, ""))
                self.assertIn("[LLVM_CAPTURE] new:", run.stderr)
                self.assertIn("Bad machine code", run.stderr)
                self.assertFalse((out / "report.json").exists())


if __name__ == "__main__":
    unittest.main()
