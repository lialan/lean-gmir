"""Regressions of the Phase 01 audit on GMIR.

The branch snapshots come from llc 23.1.4. See the README next to them.
"""
from pathlib import Path
import tempfile
import unittest

import native_report
import region_fixtures as fx
from test_regions import gmir
from worker import BIN


def setUpModule():
    # The subject is strict replay, tampering or the library audit.
    fx.real_library_checks()


class Operands(unittest.TestCase):
    """6.2. Wrong operand lists end in a diagnostic."""

    @unittest.skipUnless(BIN.is_file(), "requires a built GMIR worker and Lean")
    def test_batch_goes_on(self):
        good = fx.pairs()["two_adjacent"]
        wrong = fx.block("%r = G_SEXT_INREG %x", "%r"), fx.block("%r = G_ADD %x", "%r")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for k, name in enumerate(("a.mir", "b.mir")):
                (root / name).write_text(fx.module(dict(bad=wrong[k], good=good[k])))
            out = gmir("diff", root / "a.mir", root / "b.mir", "--forward", "--output", root / "out")
            native_report.completed(out)
            rows = native_report.functions(root / "out")
            self.assertEqual(rows["bad"]["status"], "INVALID_INPUT")
            self.assertEqual(rows["good"]["regions"][0]["status"], "REGION_PROVED")


if __name__ == "__main__":
    unittest.main()
