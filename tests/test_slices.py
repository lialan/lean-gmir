import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"integration"))
import gisel
from slices import project

BODY = """bb.0:
%0:_(p0) = COPY $x0
%1:_(p0) = COPY $x1
%2:_(i32) = G_LOAD %0(p0) :: (load (i32))
%3:_(i32) = G_CONSTANT i32 0
%4:_(i32) = G_ADD %2, %3
G_STORE %4(i32), %1(p0) :: (store (i32))
RET_ReallyLR"""
HEAD = BODY.replace("%4(i32)", "%2(i32)").replace("%0", "%12")


def dump(body):
    return "---\nname: f\nbody: |\n  " + body.replace("\n", "\n  ") + "\n...\n"


class Slices(unittest.TestCase):
    def test_diff(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            a, b = d/"a.mir", d/"b.mir"
            a.write_text(dump(BODY))
            b.write_text(dump(HEAD))
            data = subprocess.check_output([gisel.BIN, "diff", a, b, "--output", d/"out"])
            self.assertEqual(json.loads(data)["counts"], {"SLICE_PROVED": 1})
            result = json.loads((d/"out/report.json").read_bytes())["functions"]["f"]
            self.assertEqual(result["boundary"]["inputs"], ["load1"])
            for direction in ("forward", "reverse"):
                self.assertEqual(result[direction]["replay"], "ACCEPTED")

    def test_slice(self):
        decl, a, b, info = project(BODY.splitlines(), HEAD.splitlines(), False)
        self.assertEqual(decl, "inputs %in0:_(i32)\n")
        self.assertIn("G_ADD", a)
        self.assertEqual(b, "ret %in0\n")
        self.assertEqual([x[0] for x in info["memory"]], ["load", "store"])

    def test_memory_boundary(self):
        changes = [
            HEAD.replace("%1(p0)", "%12(p0)"),
            HEAD.replace("%12(p0)", "%1(p0)"),
            HEAD.replace("load (", "volatile load ("),
            HEAD.replace("load (", "monotonic load ("),
            HEAD.replace("store (i32)", "store (i16)"),
            HEAD.replace("RET_", "G_STORE %2(i32), %1(p0) :: (store (i32))\nRET_"),
            HEAD.replace("G_ADD", "G_UNKNOWN"),
            HEAD.replace("G_ADD", "G_UDIV"),
            HEAD.replace("%4:_", "%3:_"),
            HEAD.replace("%1:_", "%5:_"),
        ]
        for head in changes:
            with self.subTest(head=head), self.assertRaises(gisel.Unsupported):
                project(BODY.splitlines(), head.splitlines(), False)

    def test_mmo(self):
        left = BODY.splitlines()
        right = BODY.replace("load (i32)", "load (i32), align 16").splitlines()
        result = gisel.compare(left, right, None, {}, False, True)
        self.assertEqual(result["status"], "MEMORY_OPERAND_CHANGE")
        self.assertEqual(result["changes"][0]["line"], 4)

    def test_bit_equalities(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            for a,b in [("G_MUL %x, i32 8", "G_SHL %x, i16 3"),
                        ("G_UBFX %x, i32 0, i32 8", "G_AND %x, i32 255")]:
                result = gisel.directions(d, {}, "inputs %x:_(i32)\n",
                                          f"%a:_(i32) = {a}\nret %a\n",
                                          f"%b:_(i32) = {b}\nret %b\n")
                self.assertEqual(result["status"], "PROVED")
