"""Regression tests for PR extraction, independent of a network checkout."""
import json
from pathlib import Path
import tempfile
import unittest

from tests.test_live_pr import gisel, live_pr, mir, verify
from tests.test_worker import evaluate as evaluate_row


class RecentFixtures(unittest.TestCase):
    def test_already_applied_negative_test(self):
        name = "llvm/test/CodeGen/AMDGPU/fail.ll"
        ir = "define void @f() { ret void }\n"
        test = "; RUN: not llc -global-isel -mtriple=amdgpu12.50 %s 2>&1 | FileCheck %s\n" + ir
        with tempfile.TemporaryDirectory() as tmp:
            result = verify(gisel.BIN, Path(tmp), [{name: test}], initial={name: ir}, main={name: test})
            report = json.loads((Path(result["output"])/"report.json").read_text())
            self.assertEqual(report["patchStatus"], "TESTS_ALREADY_PRESENT")
            self.assertEqual(report["counts"], {"SKIPPED": 1})
            self.assertEqual(result["summary"]["verdict"], "EMPTY")
            self.assertNotIn("compilers", report)
        with tempfile.TemporaryDirectory() as tmp:
            result = verify(gisel.BIN, Path(tmp), [{name: test}], initial={name: ir},
                            main={name: ir.replace("@f", "@g")}, conflict=True)
            self.assertEqual(result["status"], "PATCH_CONFLICT")


class BFloatPacking(unittest.TestCase):
    def test_concat_is_a_representation_operation(self):
        body = """%s:_(<4 x i32>) = G_ADD %x, %y
%t:_(<4 x i16>) = G_TRUNC %s
%b:_(<4 x bf16>) = G_BITCAST %t
%v:_(<8 x bf16>) = G_CONCAT_VECTORS %b, %b
ret %v
"""
        header = "inputs %x:_(<4 x i32>), %y:_(<4 x i32>)\n"
        mir.read_rewrite(header + body + "=>\n" + body)
        for op in ("G_FADD", "G_ADD"):
            bad = body.replace("ret %v", f"%z:_(<8 x bf16>) = {op} %v, %v\nret %z")
            with self.assertRaises(ValueError):
                mir.read_rewrite(header + body + "=>\n" + bad)


def closed_observation(text, expression, prefix=""):
    """Define the fixture on both sides and check the unique empty assignment."""
    header, body = text.split("\n", 1)
    definition = prefix + header.removeprefix("inputs ") + " = " + expression + "\n"
    source, target = body.split("\n=>\n")
    _, dag, _ = mir.read_rewrite(definition + source + "\n=>\n" + definition + target)
    return evaluate_row(dag, [])


class PoisonPacking(unittest.TestCase):
    def check_lane(self, text, lanes):
        names, dag, _ = mir.read_rewrite(text)
        self.assertEqual(names, [f"%x[{i}]" for i in range(lanes)])
        self.assertEqual(dag["inputs"], [16] * lanes)
        tail = ", i16 0" * (lanes - 1)
        self.assertTrue(closed_observation(text, "G_BUILD_VECTOR i16 0" + tail)["refines"])
        row = closed_observation(text, "G_BUILD_VECTOR %bad" + tail, "%bad:_(i16) = G_SHL i16 0, i16 16\n")
        self.assertFalse(row["refines"])
        self.assertEqual(row["outputs"][1], ["0000", "poison"])

    def test_shuffle_v2s16_scalar_pack(self):
        self.check_lane("""inputs %x:_(<2 x s16>)
%a:_(<2 x s16>) = G_SHUFFLE_VECTOR %x, %x, shufflemask(0, 1)
ret %a
=>
%w:_(s32) = G_BITCAST %x(<2 x s16>)
%lo:_(s32) = G_AND %w, i32 65535
%hi:_(s32) = G_AND %w, i32 -65536
%z:_(s32) = G_OR %lo, %hi
%b:_(<2 x s16>) = G_BITCAST %z(s32)
ret %b
""", 2)

    def test_keep_low_v4i16(self):
        self.check_lane("""inputs %x:_(<4 x i16>)
%m:_(<4 x i16>) = G_BUILD_VECTOR i16 -1, i16 -1, i16 0, i16 0
%y:_(<4 x i16>) = G_AND %x, %m
ret %y
=>
%w:_(<2 x i32>) = G_BITCAST %x(<4 x i16>)
%lo:_(i32), %hi:_(i32) = G_UNMERGE_VALUES %w
%v:_(<2 x i32>) = G_BUILD_VECTOR %lo, i32 0
%y:_(<4 x i16>) = G_BITCAST %v(<2 x i32>)
ret %y
""", 4)


class PayloadCases(unittest.TestCase):
    def test_bfloat_integer_producers(self):
        body = """%sh:_(<4 x i32>) = G_SPLAT_VECTOR i32 16
%t:_(<4 x i32>) = G_LSHR %x, %sh
%b:_(<4 x i16>) = G_TRUNC %t
%v:_(<4 x bf16>) = G_BITCAST %b
ret %v
"""
        mir.read_rewrite("inputs %x:_(<4 x i32>)\n" + body + "=>\n" + body)

    def test_nan_normal_and_signed_zero_predicates(self):
        for mask, bits, expected in ((3, "7f800000", 0), (3, "7f800001", 1),
                                     (264, "007fffff", 0), (264, "00800000", 1),
                                     (264, "7f800000", 0), (96, "8000000000000000", 1),
                                     (96, "0000000000000001", 0)):
            w = len(bits) * 4
            text = (f"inputs %x:_(f{w})\n%p:_(i1) = nofpexcept G_IS_FPCLASS %x(f{w}), {mask}\n"
                    f"%e:_(i{w}) = G_ANYEXT %p(i1)\nret %e\n=>\n"
                    f"%i:_(i{w}) = G_BITCAST %x(f{w})\n"
                    f"%cmp:_(i32) = G_ICMP intpred(eq), %i, i{w} 0\n")
            text += "ret %cmp\n" if w == 32 else "%out:_(i64) = G_ANYEXT %cmp(i32)\nret %out\n"
            row = dict(obligation=text, boundary={})
            live_pr.live_slices.class_predicate(row)
            names, dag, _ = mir.read_rewrite(row["obligation"])
            self.assertEqual((names, dag["inputs"]), (["%x"], [w]))
            literal = f"%bits:_(i{w}) = G_CONSTANT i{w} {int(bits, 16)}\n"
            result = closed_observation(row["obligation"], f"G_BITCAST %bits(i{w})", literal)
            self.assertEqual(result["outputs"][0][0], str(expected))
