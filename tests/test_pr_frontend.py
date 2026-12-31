"""Regression tests for PR extraction, independent of a network checkout."""
import json
from pathlib import Path
import tempfile
import unittest

from tests.test_live_pr import gisel, mir, verify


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


class PayloadCases(unittest.TestCase):
    def test_bfloat_integer_producers(self):
        body = """%sh:_(<4 x i32>) = G_SPLAT_VECTOR i32 16
%t:_(<4 x i32>) = G_LSHR %x, %sh
%b:_(<4 x i16>) = G_TRUNC %t
%v:_(<4 x bf16>) = G_BITCAST %b
ret %v
"""
        mir.read_rewrite("inputs %x:_(<4 x i32>)\n" + body + "=>\n" + body)
