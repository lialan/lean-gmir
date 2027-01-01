"""A function with a wrong operand list does not stop the comparison of the other functions."""
import json
from pathlib import Path
import tempfile
import unittest

import region_fixtures as fx
from gmir_cli import gmir


def setUpModule():
    # The subject is strict replay, tampering or the library audit.
    fx.real_library_checks()


class Operands(unittest.TestCase):
    def test_batch_goes_on(self):
        good = fx.pairs()["two_adjacent"]
        wrong = fx.block("%r = G_SEXT_INREG %x", "%r"), fx.block("%r = G_ADD %x", "%r")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for k, name in enumerate(("a.mir", "b.mir")):
                (root / name).write_text(fx.module(dict(bad=wrong[k], good=good[k])))
            out = gmir("diff", root / "a.mir", root / "b.mir", "--forward", "--output", root / "out")
            # A known limit (docs/supported.md, "Input form 2"). Wanted: INVALID_INPUT for `bad`, and REGION_PROVED for `good`.
            self.assertEqual((out.returncode, out.stdout), (2, ""), out.stderr)
            diagnostic = json.loads(out.stderr[out.stderr.rindex("mir-diagnostic: ") + len("mir-diagnostic: "):])
            self.assertEqual((diagnostic["code"], diagnostic["side"]), ("LLVM_CAPTURE", "old"))
            self.assertIn("*** Bad machine code: Too few operands ***\n- function:    bad\n", diagnostic["stderr"])
            self.assertFalse((root / "out/report.json").exists())


if __name__ == "__main__":
    unittest.main()
