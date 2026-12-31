"""Phase 2.10.5. Real LLVM instruction selection, function claims and strict replay."""
from pathlib import Path
import subprocess
import tempfile
import unittest

import native_report
import region_fixtures as fx
from test_machine_add import INPUT, ARGS
from test_region_compose import AXIOMS
from test_region_report import replay
from test_regions import gmir


def capture(stop):
    return subprocess.check_output([fx.LLC, *ARGS, "-stop-after=" + stop, INPUT, "-o", "-"], text=True)


@fx.real_library_check
class Production(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.generic = capture("legalizer")
        cls.selected = capture("instruction-select")

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_machine_theorems(self):
        subprocess.run(["lake", "env", "lean", "tests/machine/Add.lean"], cwd=fx.ROOT, check=True)

    def test_capture_routes(self):
        before = self.root / "banked.mir"
        before.write_text(subprocess.check_output([fx.LLC, *ARGS, "-stop-before=instruction-select",
                                                   INPUT, "-o", "-"], text=True))
        command = "llc -mcpu=gfx1250 -run-pass=instruction-select %s"
        saved = fx.offline(self.root / "saved", dict(base=dict(before=self.generic, after=self.selected)))
        # `gmir pass` runs the compiler of the product. It compares the snapshots with the dumps of the same process.
        for args, capture in ((("pass", before, "--run", command), ("native", "pass")), (("offline", saved), ("supplied", "not-run"))):
            with self.subTest(args[0]):
                out = self.root / args[0]
                native_report.completed(gmir(*args, "--output", out))
                row = native_report.functions(out)["sum"]
                self.assertEqual((row["status"], row["scope"], row["semanticProfile"]), ("PROVED", "Function", "gmir-to-machine-v1"))
                self.assertEqual(row["function"]["axioms"], AXIOMS)
                self.assertEqual((row["captureSource"], row["pairCheck"]), capture)
                manifest, = native_report.accepted(out, replay(out))
                self.assertEqual(manifest["function"], row["function"])
        after = self.root / "selected.mir"
        after.write_text(self.selected.replace("amdgcn-amd-amdhsa", "amdgcn-amd-amdpal"))
        for name in ("diff", "spaced"):
            if name == "spaced":
                for path in (before, after):
                    path.write_text(path.read_text().replace("--- |", "---  |"))
            out = self.root / name
            native_report.completed(gmir("diff", before, after, "--output", out))
            row = native_report.functions(out)["sum"]
            self.assertEqual((row["status"], row["reason"]), ("UNSUPPORTED", "target or SSA transition"))


if __name__ == "__main__":
    unittest.main()
