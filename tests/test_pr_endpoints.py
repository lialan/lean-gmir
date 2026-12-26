"""PR selection at FileCheck and compiler boundaries."""
from pathlib import Path
import unittest
from unittest.mock import patch

from tests.test_pr_infra import FILE, MIR, gisel, live_ir, live_pr, test_live_pr
import live_checks


class CheckOwners(unittest.TestCase):
    run_line = "; RUN: llc -mtriple=aarch64 -global-isel %s | FileCheck %s --check-prefix=GI\n"
    defs = "define void @other() { ret void }\ndefine void @func() { ret void }\n"

    def selects(self, old, new, expected):
        for a, b in ((old, new), (new, old)):
            lines, fresh = live_pr.ir_selection(test_live_pr.Frontend.change(a, b), b)
            self.assertFalse(fresh)
            self.assertEqual(set(live_ir.selected(live_ir.definitions(b), lines)), set(expected))

    def check(self, label, expected=("func",), *, run=None, prefix="GI", defs=None):
        text = (run or self.run_line) + (defs or self.defs).replace(
            "\ndefine", f"\n; GI-LABEL: {label}\n; {prefix}: old\ndefine")
        self.selects(text, text.replace("old", "new"), expected)

    def test_p1975_mir_label(self):
        self.check("name:       func")

    def test_p1976_quoted_mir_name(self):
        self.check("name: 'func'")

    def test_p1977_ir_symbol_label(self):
        self.check("@func")

    def test_p1978_escaped_ir_symbol(self):
        self.check(r'@"f\75nc"')

    def test_p1979_signature_prefix(self):
        self.check("@func(")

    def test_p1980_shared_label_prefix(self):
        self.check("func:", run=self.run_line.replace("prefix=GI", "prefixes=GI,ARM"), prefix="ARM")
        self.check("func:", (), run=self.run_line + self.run_line.replace("GI", "ARM"), prefix="ARM")

    def test_p1981_inactive_default_prefix(self):
        old = self.run_line + "; CHECK-LABEL: other:\n; CHECK: old\n" + self.defs
        self.selects(old, old.replace("old", "new"), ())

    def test_p1982_trailing_labeled_block(self):
        old = self.run_line + self.defs + "; GI-LABEL: other:\n; GI: old\n; GI-LABEL: func:\n; GI: stay\n"
        self.selects(old, old.replace("old", "new"), ["other"])

    def test_p1983_fallback_count_directive(self):
        old = self.run_line + "; GI-COUNT-1: warning: Instruction selection used fallback path for func\n" + self.defs
        self.selects(old, old.replace("GI-COUNT-1:", "GI-NOT:"), ["func"])

    def test_p1984_renumbering_does_not_hide_check(self):
        old = (self.run_line + "; GI-LABEL: other:\n; GI: old\n" + self.defs.replace(
            "@other() {", "@other() #0 {") + "attributes #0 = { nounwind }\n")
        self.selects(old, old.replace("old", "new").replace("#0", "#1"), ["other"])

    def test_p1985_quoted_assembly_label(self):
        self.check('"function name":', ["function name"], defs=self.defs.replace("@func", '@"function name"'))

    def test_p1986_deletion_in_trailing_block(self):
        old = self.run_line + self.defs + "; GI-LABEL: func:\n; GI-NEXT: ret\n"
        self.selects(old, old.replace("; GI-NEXT: ret\n", ""), ["func"])


class GenericCapture(unittest.TestCase):
    def capture(self, stop, arch="aarch64", cut="reg-bank-select"):
        cmd = f"llc -global-isel -mtriple={arch} {stop} %s"
        flags = gisel.options(cmd)
        self.assertEqual(gisel.cuts(flags, "", ["legalizer"]), [cut])
        with patch.object(gisel.subprocess, "run", side_effect=RuntimeError("record")) as proc, \
                self.assertRaisesRegex(RuntimeError, "record"):
            gisel.compile_side("llc", flags, Path("test.ll"), cut, Path("unused"))
        self.assertEqual([s for s in proc.call_args.args[0] if s.startswith("-stop-")], ["-stop-before=" + cut])
        self.assertIn(stop, flags)

    def test_p1987_before_instruction_selection(self):
        self.capture("-stop-before=instruction-select")

    def test_p1988_after_register_bank_selection(self):
        self.capture("-stop-after=reg-bank-select", "i686")

    def test_p1989_pseudo_expansion(self):
        self.capture("-stop-after=aarch64-expand-pseudo", "arm64")
        with self.assertRaises(ValueError):
            self.capture("-stop-after=aarch64-expand-pseudo", "x86_64")

    def test_p1990_si_memory_legalization(self):
        self.capture("-stop-after=si-memory-legalizer", "amdgpu9.00", gisel.BANK_SELECT)
        with self.assertRaises(ValueError):
            self.capture("-stop-after=si-memory-legalizer", "aarch64")

    def test_p1991_wrong_bank_stage(self):
        flags = gisel.options("llc -global-isel -mtriple=amdgcn -stop-after=instruction-select %s")
        with patch.object(gisel.subprocess, "run", side_effect=RuntimeError("must reject before invocation")), \
                self.assertRaises(ValueError):
            gisel.compile_side("llc", flags, Path("test.ll"), "reg-bank-select", Path("unused"))

    def failed_build(self, error):
        cmd = "llc -global-isel -mtriple=aarch64 -stop-after=instruction-select %s -o - | FileCheck %s"
        src = "; RUN: " + cmd + "\ndefine void @f() { ret void }\n"
        manifest = {"head": {"AArch64": {}, "FileCheck": {}}}
        report = dict(runs=[], main="base", patchedTree="head", passHints=[], _tools=manifest)
        with patch.object(live_ir, "builds", side_effect=ValueError("missing baseline")), \
                patch.object(live_ir, "trusted_tool", return_value=dict(path="tool")), \
                patch.object(gisel.subprocess, "run", side_effect=error):
            live_ir.analyze(report, "x.ll", Path("x.ll"), src, None)
        row, = report["runs"]
        self.assertEqual(row["status"], "TOOL_ERROR")
        self.assertIn("missing baseline", row["reason"])
        return row

    def test_p1992_patched_only_manifest_with_main_revision(self):
        from subprocess import CompletedProcess
        ok = CompletedProcess([], 0, b"output", b"")
        self.assertEqual(self.failed_build([ok, ok])["regression"], "PASSED")

    def test_p1993_dual_failure_attribution(self):
        row = self.failed_build([OSError("no diagnostic llc")])
        self.assertIn("no diagnostic llc", row["reason"])

    def test_p1994_malformed_tool_table(self):
        report = {"_tools": {"head": {"AArch64": [], "FileCheck": {}}}, "patchedTree": "head"}
        run = dict(command="llc -global-isel -mtriple=aarch64 -stop-after=instruction-select %s | FileCheck %s",
                   status="UNSUPPORTED", reason="generic capture unavailable")
        live_checks.snapshot_test(report, run, Path("test.ll"))
        self.assertIn("generic capture unavailable", run["reason"])
        self.assertIn("trusted", run["reason"])



class IndependentInput(unittest.TestCase):
    source = MIR.replace("run-pass=legalizer", "run-pass=aarch64-prelegalizer-combiner").replace(
        "    %y:_(i32) = G_ADD %x, i32 0", "    %zero:_(i32) = G_CONSTANT i32 0\n    %y:_(i32) = G_ADD %x, %zero")
    output = ["bb.0:", "liveins: $w0", "%x:_(i32) = COPY $w0", "$w0 = COPY %x(i32)",
              "RET_ReallyLR implicit $w0"]

    def check(self, text, *, pair=True, eligible=True, fails=False):
        report = dict(pr=7, main="base", patchedTree="head", files=["llvm/lib/CodeGen/GlobalISel/Combiner.cpp"],
                      runs=[], _tools={"head": {"AArch64": {}}})
        if pair:
            report["_tools"]["base"] = {"AArch64": {}}
        target = dict(triple="aarch64", layout="e")
        ok = target, {"identity": self.output}
        dumps = [(dict(error="timeout"), {}) if fails else ok, ok]
        with patch.object(live_ir, "trusted_tool", return_value=dict(path="llc", trustedLocal=True)), \
                patch.object(gisel, "compile_side", side_effect=dumps) as compile_side:
            row, = live_pr.analyze(FILE, text, None, {}, report=report, path=Path("input.mir"))
            self.assertEqual(compile_side.call_count, 2 if eligible else 0)
        item = row["functions"]["identity"]
        self.assertEqual(item["status"], "UNSUPPORTED")
        self.assertNotIn("obligation", item)
        if eligible:
            comparison = item["compilerComparison"]
            self.assertEqual(comparison["inputToNew"]["status"], "PENDING")
            direct = live_pr.analyze(FILE, self.source, None, {})
            self.assertEqual(comparison["inputToNew"]["obligation"], next(direct)["functions"]["identity"]["obligation"])
            if fails:
                self.assertEqual(row["status"], "TOOL_ERROR")
                self.assertNotIn("inputToOld", comparison)
        else:
            self.assertNotIn("compilerComparison", item)

    def test_p1995_sparse_combiner_expectation(self):
        self.check(self.source.replace("CHECK-NEXT:", "CHECK:"))

    def test_p1996_unexpanded_regex(self):
        self.check(self.source.replace("RET_ReallyLR", "{{RET.*}}", 1))

    def test_p1997_missing_output_label(self):
        self.check(self.source.replace("CHECK-LABEL", "COM"))

    def test_p1998_unbound_output_capture(self):
        self.check(self.source.replace("[[COPY]]", "[[MISSING]]"))

    def test_p1999_missing_postlegalizer_expectation(self):
        src = self.source.replace("prelegalizer", "postlegalizer").replace("body:", "legalized: true\nbody:")
        self.check(src.replace("CHECK-NEXT:", "CHECK-DAG:"))

    def test_p2000_independent_capture_with_failed_baseline(self):
        self.check(self.source.replace("CHECK-NEXT:", "CHECK:"), fails=True)

    def test_no_unrequested_build_or_partial_input(self):
        sparse = self.source.replace("CHECK-NEXT:", "CHECK:")
        self.check(sparse, pair=False, eligible=False)
        for text in (sparse.replace("%y:_(i32)", "%y:_(f32)"), sparse.replace("%x, %zero", "%x, %unknown"),
                     sparse.replace("G_ADD", "G_LOAD"), sparse.replace("aarch64-prelegalizer-combiner", "legalizer"),
                     sparse.replace("    %x:", "    bb.1:\n    %x:")):
            self.check(text, eligible=False)
