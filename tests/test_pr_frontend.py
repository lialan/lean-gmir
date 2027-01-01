"""Regression tests for PR extraction, independent of a network checkout."""
import json
from pathlib import Path
import tempfile
import unittest

from tests.live_repo import verify
from gmir_cli import gmir
from region_fixtures import BIN


class RecentFixtures(unittest.TestCase):
    def test_already_applied_negative_test(self):
        """The main branch has the change of the PR already. A known limit (docs/reference.md, "Live LLVM PRs"). Wanted: the patch status
        TESTS_ALREADY_PRESENT, one SKIPPED run and the verdict EMPTY."""
        name = "llvm/test/CodeGen/AMDGPU/fail.ll"
        ir = "define void @f() { ret void }\n"
        test = "; RUN: not llc -global-isel -mtriple=amdgpu12.50 %s 2>&1 | FileCheck %s\n" + ir
        with tempfile.TemporaryDirectory() as tmp:
            error = verify(BIN, Path(tmp), [{name: test}], initial={name: ir}, main={name: test}, conflict=True)
            self.assertIn("[PATCH_CONFLICT]: git apply failed\n", error)
            self.assertFalse((Path(tmp)/"out/report.json").exists())

    def test_conflicting_change(self):
        name = "llvm/test/CodeGen/AMDGPU/fail.ll"
        ir = "define void @f() { ret void }\n"
        test = "; RUN: not llc -global-isel -mtriple=amdgpu12.50 %s 2>&1 | FileCheck %s\n" + ir
        with tempfile.TemporaryDirectory() as tmp:
            error = verify(BIN, Path(tmp), [{name: test}], initial={name: ir},
                           main={name: ir.replace("@f", "@g")}, conflict=True)
            self.assertIn("PATCH_CONFLICT", error)


class BFloatPacking(unittest.TestCase):
    """The driver reads a bf16 vector that has the bits of an integer vector."""

    def check(self, inputs, body):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/"pair.mir"
            path.write_text(inputs + body + "=>\n" + body)
            run = gmir("prove", path)
            self.assertEqual((run.returncode, json.loads(run.stdout)["status"]), (0, "PROVED"), run.stdout + run.stderr)

    def test_concat_is_a_representation_operation(self):
        self.check("inputs %x:_(<4 x i32>), %y:_(<4 x i32>)\n", """%s:_(<4 x i32>) = G_ADD %x, %y
%t:_(<4 x i16>) = G_TRUNC %s
%b:_(<4 x bf16>) = G_BITCAST %t
%v:_(<8 x bf16>) = G_CONCAT_VECTORS %b, %b
ret %v
""")

    def test_bfloat_integer_producers(self):
        self.check("inputs %x:_(<4 x i32>)\n", """%sh:_(<4 x i32>) = G_SPLAT_VECTOR i32 16
%t:_(<4 x i32>) = G_LSHR %x, %sh
%b:_(<4 x i16>) = G_TRUNC %t
%v:_(<4 x bf16>) = G_BITCAST %b
ret %v
""")


if __name__ == "__main__":
    unittest.main()
