"""Regression tests for PR extraction, independent of a network checkout."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tests.test_live_pr import FILE, MIR, gisel, live_ir, live_pr, mir, verify
from live_slices import amdgpu_sext_inreg, vscale_values


class RecentFixtures(unittest.TestCase):
    def test_partial_gpr_constraints(self):
        def get(text):
            run, = live_pr.analyze(FILE, text, None, {})
            return run["functions"]["identity"]

        constrained = MIR.replace("%x:_(i32)", "%x:gpr(i32)").replace("]]:_(i32)", "]]:gpr(i32)")
        self.assertEqual(get(constrained)["obligation"], get(MIR)["obligation"])
        for bad in (constrained.replace("aarch64", "riscv64"), constrained.replace("gpr", "fpr"),
                    constrained.replace("gpr(i32)", "gpr(f32)"), constrained.replace("COPY %y", "COPY %y(i8)")):
            with self.subTest(bad=bad):
                self.assertEqual(get(bad)["status"], "UNSUPPORTED")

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

    def test_mips_and_negative_sibling(self):
        for arch in ("mips", "mipsel"):
            run = f"llc -global-isel -mtriple={arch}-linux-gnu %s"
            ir = f"; RUN: not {run}\n; RUN: {run}\ndefine void @f() {{ ret void }}\n"
            report = dict(runs=[], passHints=["after-legalizer"])
            with patch.object(live_ir, "builds") as builds, patch.object(live_ir, "compare") as compare:
                live_ir.analyze(report, "a.ll", Path("a.ll"), ir, None)
                builds.assert_called_once_with(report, "Mips", Path("."))
                compare.assert_called_once()
                self.assertEqual(report["runs"][0]["status"], "SKIPPED")
                self.assertEqual(report["runs"][1]["target"], "Mips")

    def test_build_failure_is_not_a_semantics_gap(self):
        cmd = "; RUN: llc -global-isel -mtriple=mips %s\n"
        text = cmd + cmd.replace("mips", "riscv32") + "define void @f() { ret void }\n"
        report = dict(runs=[], passHints=["legalizer"])
        with patch.object(live_ir, "builds", side_effect=[ValueError("no sandbox"), {}]), \
                patch.object(live_ir, "compare") as compare:
            live_ir.analyze(report, "a.ll", Path("a.ll"), text, None)
            failed, good = report["runs"]
            self.assertEqual((failed["status"], failed["stage"]), ("TOOL_ERROR", "build"))
            self.assertEqual(good["target"], "RISCV")
            compare.assert_called_once()

    def test_sgpr_decode_is_independent(self):
        left = ["bb.0:", "liveins: $sgpr0_sgpr1", "%0:sgpr(s64) = COPY $sgpr0_sgpr1",
                "%1:sgpr(s64) = G_SEXT_INREG %0, 40", "$sgpr0_sgpr1 = COPY %1"]
        right = [*left[:2], "%x:sreg_64 = COPY $sgpr0_sgpr1",
                 "%r:sreg_64 = S_BFE_I64 %x, 2162688, implicit-def $scc", "$sgpr0_sgpr1 = COPY %r"]
        rewrite, info = amdgpu_sext_inreg(left, right)
        self.assertEqual((info["sourceWidth"], info["selectedWidth"]), (40, 33))
        self.assertIn("G_ASHR %b, i64 31", rewrite)
        mir.read_rewrite(rewrite)
        for bad in ("2162689", "0", "4194304", "2162688, implicit $scc"):
            with self.assertRaises(ValueError):
                amdgpu_sext_inreg(left, [s.replace("2162688", bad) for s in right])
        for bad in ("%x.sub0", "%other", "%r"):
            with self.assertRaises(ValueError):
                amdgpu_sext_inreg(left, [s.replace("I64 %x", "I64 " + bad) for s in right])

    def test_embedded_vscale_indicators(self):
        left = ["bb.0:", "%x:_(i64) = COPY $x0", "%s:_(i64) = G_VSCALE i64 9",
                "%r:_(i64) = G_SUB %x, %s", "$x0 = COPY %r(i64)"]
        right = [s.replace("i64 9", "i64 -9").replace("G_SUB", "G_ADD") for s in left]
        mod = "--- |\n  define void @f() vscale_range(1,16) { ret void }\n...\n"
        expected = vscale_values(left, right, "f", mod)
        self.assertEqual(expected[1]["vscaleRange"], [1, 16])
        for flag in ("|-", "|+", "|2", "|-2", "|2+ # module"):
            text = mod.replace("--- |", "--- " + flag)
            self.assertEqual(vscale_values(left, right, "f", text), expected)
            with self.assertRaises(ValueError):
                vscale_values(left, right, "f", text + mod)

    def test_vscale_shared_input_and_flags(self):
        left = ["bb.0:", "%x:_(i64) = COPY $x0", "%s:_(i64) = G_VSCALE i64 9",
                "%r:_(i64) = nuw nsw G_SUB %x, %s", "$x0 = COPY %r(i64)"]
        right = [s.replace("i64 9", "i64 -9").replace("nuw nsw G_SUB", "nsw G_ADD") for s in left]
        mod = "--- |\n  define void @f() vscale_range(1,16) { ret void }\n  define void @g() { ret void }\n...\n"
        rewrite, info = vscale_values(left, right, "f", mod)
        mir.read_rewrite(rewrite)
        self.assertEqual(info["vscaleRange"], [1, 16])
        self.assertEqual(rewrite.count("G_AND %in0, i64 15"), 2)
        self.assertIn("nuw nsw G_SUB", rewrite)
        self.assertIn("nsw G_ADD", rewrite)
        unbounded, _ = vscale_values(left, right, "g", mod)
        self.assertNotIn("G_AND", unbounded)
        for bad in (mod.replace("16", "17"), mod.replace("@f", "@g"), mod.replace("@g", "@f")):
            with self.assertRaises(ValueError):
                vscale_values(left, right, "f", bad)
        with self.assertRaises(ValueError):
            vscale_values(left, [s.replace("VSCALE i64", "VSCALE i32") for s in right], "f", mod)
