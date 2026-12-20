from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"integration"))
import gisel
from region_fixtures import check_slice
from cfg import flatten
from mir import read_rewrite

DIAMOND = """bb.0:
successors: %bb.1(0x40000000), %bb.2(0x40000000)
%0:_(i1) = COPY $w0
%1:_(i32) = COPY $w1
%2:_(i32) = COPY $w2
G_BRCOND %0(i1), %bb.2
G_BR %bb.1
bb.1:
G_BR %bb.3
bb.2:
bb.3:
%3:_(i32) = G_PHI %1(i32), %bb.1, %2(i32), %bb.2
$w0 = COPY %3(i32)
RET_ReallyLR implicit $w0"""
SELECT = DIAMOND.split("G_BRCOND")[0].replace(DIAMOND.splitlines()[1]+"\n","") + """%3:_(i32) = G_SELECT %0(i1), %2, %1
$w0 = COPY %3(i32)
RET_ReallyLR implicit $w0"""


class ControlFlow(unittest.TestCase):
    def test_phi(self):
        a = flatten(DIAMOND.splitlines())
        inputs, src, dst, _ = gisel.project(a, SELECT.splitlines(), False)
        _, dag, _ = read_rewrite(inputs+src+"=>\n"+dst)
        self.assertEqual(*dag["outputs"][0])
        self.assertIn("G_SELECT",src)

    def test_compare(self):
        with tempfile.TemporaryDirectory() as tmp:
            cache = {}
            for s, expected in [(SELECT, "CFG_PROVED"),
                                (SELECT.replace("%2, %1","%1, %2"), "CFG_REFUTED")]:
                result = gisel.compare(DIAMOND.splitlines(), s.splitlines(), Path(tmp), cache, False, "e")
                self.assertEqual(result["status"], "CFG_PENDING")
                checked = check_slice(Path(tmp), result)
                self.assertEqual(checked["status"], expected.removeprefix("CFG_"))
                self.assertEqual(checked["forward"]["replay"], "ACCEPTED")

    def test_return_copy_order(self):
        define = "%4:_(i32) = COPY %3(i32)"
        use = "$w0 = COPY %4(i32)"
        copy = "$w0 = COPY %3(i32)"
        flatten(DIAMOND.replace(copy, define + "\n" + use).splitlines())
        with self.assertRaises(gisel.Unsupported):
            flatten(DIAMOND.replace(copy, use + "\n" + define).splitlines())

    def test_reject(self):
        for m in [("G_BR %bb.3","G_BR %bb.0"), ("%bb.1(0x","%bb.3(0x"),
                  ("bb.3:", "bb.3:\n%4:_(i32) = G_CONSTANT i32 0"),
                  ("bb.3:", "bb.3:\n$w1 = COPY %1(i32)"),
                  ("%2(i32), %bb.2","%2(i32), %bb.1"), ("G_BR %bb.3","G_BR %bb.4"),
                  ("bb.2:", "bb.2:\nG_STORE %1, %2"), ("%2(i32), %bb.2","%3(i32), %bb.2")]:
            with self.subTest(m=m), self.assertRaises(gisel.Unsupported):
                flatten(DIAMOND.replace(*m).splitlines())
