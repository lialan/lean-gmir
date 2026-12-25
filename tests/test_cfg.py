from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"integration"))
import fixed
import gisel
import live_pr
import mir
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


VECTOR = """bb.0:
%cond:_(i32) = COPY $w0
%x:_(<4 x i32>) = COPY $q0
%y:_(<4 x i32>) = COPY $q1
%pad:_(<4 x i32>) = G_IMPLICIT_DEF
%test:_(i1) = G_TRUNC %cond
G_BRCOND %test, %bb.2
bb.1:
%a:_(<4 x i32>) = G_SHUFFLE_VECTOR %x, %pad, shufflemask(1, 0, 3, 2)
G_BR %bb.3
bb.2:
%b:_(<4 x i32>) = G_SHUFFLE_VECTOR %y, %pad, shufflemask(2, 3, 0, 1)
bb.3:
%v:_(<4 x i32>) = G_PHI %b, %bb.2, %a, %bb.1
%idx:_(i64) = G_CONSTANT i64 2
%r:_(i32) = G_EXTRACT_VECTOR_ELT %v, %idx
$w0 = COPY %r
RET_ReallyLR implicit $w0"""
SCALAR = """bb.0:
successors: %bb.2, %bb.1
%cond:_(i32) = COPY $w0
%x:_(<4 x i32>) = COPY $q0
%y:_(<4 x i32>) = COPY $q1
%test:_(i1) = G_TRUNC %cond(i32)
G_BRCOND %test(i1), %bb.2
bb.1:
%i:_(i64) = G_CONSTANT i64 3
%a:_(i32) = G_EXTRACT_VECTOR_ELT %x, %i
G_BR %bb.3
bb.2:
%j:_(i64) = G_CONSTANT i64 0
%b:_(i32) = G_EXTRACT_VECTOR_ELT %y, %j
bb.3:
%r:_(i32) = G_PHI %b(i32), %bb.2, %a(i32), %bb.1
$w0 = COPY %r(i32)
RET_ReallyLR implicit $w0"""


def fixture(before, after):
    checks = ["; CHECK-LABEL: name: f", "; CHECK: " + after.splitlines()[0]]
    checks.extend("; CHECK-NEXT: " + line for line in after.splitlines()[1:])
    left, right = live_pr.extract("f", checks + before.splitlines(), "CHECK")
    return gisel.compare(left, right, None, {}, False, "e", fixture=True, forward=True, triple="aarch64")


class ControlFlow(unittest.TestCase):
    def test_inferred_types(self):
        plain = DIAMOND.replace("%0(i1)", "%0").replace("%1(i32)", "%1").replace("%2(i32)", "%2")
        self.assertEqual(flatten(plain.splitlines()), flatten(DIAMOND.splitlines()))
        for old, new in [("G_BRCOND %0", "G_BRCOND %1"), ("G_BRCOND %0", "G_BRCOND %0(s1)"),
                         ("G_PHI %1", "G_PHI %0"), ("G_PHI %1", "G_PHI %1(i16)"),
                         ("G_PHI %1", "G_PHI %missing"), ("%2, %bb.2", "%2, %bb.1")]:
            with self.subTest(new=new), self.assertRaises(gisel.Unsupported):
                flatten(plain.replace(old, new).splitlines())

    def test_cfg_checks(self):
        for entry, expected in [("bb.7:", ["bb.7:"]), ("liveins: $w0", ["bb.0:", "liveins: $w0"])]:
            lines = ["; CHECK-LABEL: name: f", "; CHECK: " + entry]
            self.assertEqual(live_pr.expected(lines, "CHECK", "f"), expected)
        plain = SCALAR.replace("successors: %bb.2, %bb.1\n", "").replace("%test(i1)", "%test")
        self.assertEqual(fixture(plain, SCALAR)["status"], "NO_GMIR_CHANGE")
        self.assertEqual(fixture(plain, "bb.0:\n" + SCALAR)["status"], "UNSUPPORTED")
        self.assertEqual(fixture(plain, SCALAR.replace("bb.1", "bb.7"))["status"], "CFG_PENDING")
        swapped = SCALAR.replace("%b(i32), %bb.2, %a(i32), %bb.1", "%b, %bb.1, %a, %bb.2")
        self.assertIn("non-dominating", fixture(VECTOR, swapped)["reason"])

    def test_conflicting_use_types(self):
        for old, new in [("%cond(i32)", "%cond(i16)"), ("%r(i32)", "%r(i16)")]:
            with self.subTest(old=old), self.assertRaisesRegex(gisel.Unsupported, "operand type"):
                flatten(SCALAR.replace(old, new).splitlines())

    def test_shuffle_lanes(self):
        row = fixture(VECTOR, SCALAR)
        self.assertEqual(row["status"], "CFG_PENDING")
        raw = mir.parse_text(row["obligation"])
        flat, _ = fixed.expand(raw, raw["pointers"], raw["pointer_outputs"])
        for side in ("source", "target"):
            trunc, select = flat[side]
            self.assertEqual(trunc[1:], ["G_TRUNC", [1], ["%in2"]])
            self.assertEqual(select[1:], ["G_SELECT", [32], [trunc[0], "%in1[0]", "%in0[3]"]])
        live = fixture(VECTOR.replace("(1, 0, 3, 2)", "(1, 0, 4, 2)"), SCALAR)
        with self.assertRaisesRegex(mir.Unsupported, "G_IMPLICIT_DEF"):
            read_rewrite(live["obligation"])

    def test_shuffle_proof(self):
        with tempfile.TemporaryDirectory() as tmp:
            for target, status in [(SCALAR, "PROVED"), (SCALAR.replace("i64 3", "i64 2"), "REFUTED")]:
                result = check_slice(Path(tmp), fixture(VECTOR, target))
                self.assertEqual(result["status"], status)
                self.assertEqual(result["forward"]["replay"], "ACCEPTED")
                if status == "PROVED":
                    self.assertEqual(result["reverse"]["replay"], "ACCEPTED")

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
