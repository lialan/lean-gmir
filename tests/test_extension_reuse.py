"""Phase 2.11 E. A claim with a target operation is another claim than the one with its generic expansion."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import native_report
import region_fixtures as fx
from test_region_report import replay
from test_regions import RETURN, gmir
from test_selected import capture
from test_smin3 import TARGET


def pair(target, generic=False):
    """The generic donor and the expansion have the same two minimum operations."""
    functions = {}
    for name, last in (("minimum", "%z"), ("wrong", "%x")):
        if not target:
            code = "%t = G_SMIN %y, %x\n%r = G_SMIN %t, %z"
        elif generic:
            code = f"%t = G_SMIN %x, %y\n%r = G_SMIN %t, {last}"
        else:
            code = f"%r = G_AMDGPU_SMIN3 %x, %y, {last}"
        functions[name] = [*fx.block(code, "%r", entry=3), RETURN]
    return fx.module(functions)


def run(root, name, old, new, *options):
    out = root / name
    native_report.completed(gmir("diff", old, new, "--forward", *options, "--output", out))
    return native_report.functions(out)


def mir(path, text, *flags):
    path.write_text(text)
    subprocess.run([fx.LLC, *flags, "-run-pass=none", "-verify-machineinstrs", path, "-o", os.devnull], check=True)
    return path


CLAIMS = {"minimum": "PROVED", "wrong": "REFUTED"}


@fx.real_library_check
class Production(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_the_target_operation_and_its_expansion(self):
        """E05. One verdict for the two texts, two claims, and strict replay of each."""
        before = mir(self.root / "before.mir", pair(False), *TARGET)
        texts = set()
        for name, generic in (("target", False), ("expansion", True)):
            rows = run(self.root, name, before, mir(self.root / (name + "-after.mir"), pair(True, generic), *TARGET))
            again = {x["name"]: x for x in native_report.accepted(self.root / name, replay(self.root / name))}
            for function, status in CLAIMS.items():
                with self.subTest(name=name, function=function):
                    row = rows[function]
                    self.assertEqual((row["status"], row["scope"]), (status, "Function"), row.get("reason"))
                    self.assertEqual(again[function]["function"], row["function"])
                    text = native_report.claim(self.root / name, row)
                    # The claim of the target operation also proves that its expansion has the meaning of the operation.
                    self.assertEqual("AMDGPUGMIR.smin3" in text, name == "target")
                    texts.add(text)
        self.assertEqual(len(texts), 2 * len(CLAIMS))

    def test_selected_isolation(self):
        """E06. The addition before and after instruction selection."""
        text = capture("legalizer")
        old = mir(self.root / "sum.mir", text, "-mcpu=gfx1250")
        swapped = mir(self.root / "swap.mir", text.replace("G_ADD %0, %1", "G_ADD %1, %0"), "-mcpu=gfx1250")
        selected = mir(self.root / "selected.mir", capture("instruction-select"), "-mcpu=gfx1250")
        left = run(self.root, "generic", old, swapped)["sum"]
        right = run(self.root, "machine", old, selected, "--semantic-profile", "gmir-to-machine")["sum"]
        self.assertEqual((left["status"], right["status"]), ("PROVED", "PROVED"))
        self.assertNotEqual(left["semanticKey"], right["semanticKey"])
        for name in ("machine", "generic"):
            row, = native_report.accepted(self.root / name, replay(self.root / name))
            self.assertEqual(row["function"]["status"], "PROVED")


if __name__ == "__main__":
    unittest.main()
