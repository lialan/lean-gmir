import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"integration"))
import gisel


BODY = """---
name: f
legalized: false
regBankSelected: false
selected: false
failedISel: false
body: |
  bb.1:
    liveins: $w0
    %0:_(i32) = COPY $w0
    %2:_(i32) = G_CONSTANT i32 0
    %1:_(i32) = G_ADD %0, %2
    $w0 = COPY %1(i32)
    RET_ReallyLR implicit $w0
...
"""


class Review(unittest.TestCase):
    def test_run(self):
        line, = gisel.runs("; RUN: llc -global-isel=0 %s\n; RUN: llc < %s -global-isel \\\n"
                           "; RUN: -mtriple amdgcn -stop-after=legalizer -o - | FileCheck %s")
        args = gisel.options(line)
        self.assertEqual(args, ["-global-isel", "-mtriple=amdgcn", "-stop-after=legalizer"])
        self.assertEqual(gisel.cuts(args, ""), ["after-legalizer"])
        hints = gisel.pass_hints(["llvm/lib/CodeGen/GlobalISel/IRTranslator.cpp",
                                  "llvm/lib/Target/AMDGPU/AMDGPUPostLegalizerCombiner.cpp"])
        self.assertEqual(gisel.cuts(args[:-1], "", hints), ["ir-translator", "amdgpu-reg-bank-select"])
        self.assertEqual(gisel.cuts(args[:-1], ""), ["legalizer", "amdgpu-reg-bank-select"])
        self.assertEqual(gisel.cuts(args, "", hints), ["after-legalizer"])
        self.assertEqual(gisel.options("llc -global-isel %s 2>&1 | FileCheck %s"), ["-global-isel"])
        for value in ["-stop-after=bogus", "-stop-after=legalizer -stop-before=legalizer", "2>file", "-load=plugin", "@args", "$(touch file)", "-o path", "-global-isel=0"]:
            with self.assertRaises(ValueError):
                gisel.options("llc -global-isel %s " + value)

    def test_irtranslator(self):
        line = "llc -global-isel -mattr=+sve -aarch64-enable-gisel-sve -stop-after=ir-translator %s"
        args = gisel.options(line)
        self.assertEqual(gisel.cuts(args, ""), ["ir-translator"])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/"test.ll"
            with patch.object(gisel.subprocess, "run", return_value=subprocess.CompletedProcess(
                    [], 0, BODY.encode(), b"")) as run:
                _, functions = gisel.compile_side("llc", args, path, "ir-translator", path.with_suffix(".mir"))
                self.assertTrue(functions["f"])
                stops = [a for a in run.call_args.args[0] if a.startswith("-stop-")]
                self.assertEqual(stops, ["-stop-after=ir-translator"])
        late = BODY.replace("legalized: false", "legalized: true")
        self.assertIsNone(gisel.functions(late, "ir-translator")["f"])

    def test_virtual_copy(self):
        body = BODY.replace("G_ADD %0, %2", "COPY %0(i32)")
        lines = gisel.functions(body, "legalizer")["f"]
        _, _, code = gisel.computation(lines)
        self.assertIn("COPY %in0(i32)", code)
        with self.assertRaises(gisel.Unsupported):
            gisel.computation([x.replace("COPY %0", "COPY undef %0") for x in lines])

    def test_run_pass(self):
        for separator in ("=", " "):
            line, = gisel.runs("# RUN: llc -run-pass" + separator +
                               "aarch64-prelegalizer-combiner %s -o - | FileCheck %s", True)
            args = gisel.options(line, True)
            self.assertEqual(gisel.cuts(args, ""), ["-run-pass=aarch64-prelegalizer-combiner"])
            self.assertTrue(gisel.functions(BODY, args[0])["f"])
        with self.assertRaises(ValueError):
            gisel.options("llc -run-pass=legalizer -load=library %s", True)
        self.assertIsNone(gisel.functions(BODY, "-run-pass=legalizer")["f"])

    def test_output_copy_fixture(self):
        lines = gisel.functions(BODY, "-run-pass=combiner")["f"]
        fragment = lines[:-1]
        sig, _, code = gisel.computation(fragment, fixture=True)
        self.assertEqual(sig, (None, [("$w0", "i32")], [("$w0", "i32")]))
        self.assertTrue(code.endswith("ret %v1\n"))
        with self.assertRaises(gisel.Unsupported):
            gisel.computation(fragment)
        for other in (lines, fragment[:-1] + ["$w1 = COPY %1(i32)"],
                      fragment[:-1], fragment + ["UNKNOWN_TERMINATOR"],
                      fragment + ["%3:_(i32) = COPY $w1", "$w1 = COPY %3(i32)"]):
            result = gisel.compare(fragment, other, None, {}, False, True, fixture=True)
            self.assertEqual(result["status"], "UNSUPPORTED")

    def test_stage(self):
        self.assertTrue(gisel.functions(BODY, "legalizer")["f"])
        for field in ["failedISel", "selected", "regBankSelected", "legalized"]:
            bad = BODY.replace(field + ": false", field + ": true")
            self.assertIsNone(gisel.functions(bad, "legalizer")["f"])
        self.assertIsNone(gisel.functions(BODY, "reg-bank-select")["f"])

    def test_pr(self):
        pr = dict(head=dict(sha="a"*40), base=dict(sha="b"*40), changed_files=2)
        path = "llvm/test/CodeGen/AArch64/f.ll"
        files = [dict(filename=path,status="added"), dict(filename="other.ll",status="removed")]
        with patch.object(gisel, "github", side_effect=[pr, files, pr, b"test"]) as api:
            self.assertEqual(list(gisel.inputs(["42"], {})), [(path,b"test")])
            self.assertIn("?ref="+"a"*40, api.call_args.args[0])

    def test_report(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            test = d/"input.ll"
            test.write_text("; RUN: llc -global-isel %s\n")
            base, head = d/"base", d/"head"
            for path, text in [(base, BODY), (head, BODY.replace("%0","%42"))]:
                path.write_text("#!/bin/sh\ncat <<'END'\n" + text + "END\n")
                path.chmod(0o755)

            def run(dest):
                output = subprocess.check_output(
                    [gisel.BIN, "review", test, "--base-llc", base, "--head-llc", head,
                     "--output", d/dest], text=True)
                return json.loads(output)["counts"]

            self.assertEqual(run("result"), {"PROVED": 1, "NO_COMPARABLE_GMIR": 1})
            report = json.loads((d/"result/report.json").read_text())
            fn = report["runs"][0]["functions"]["f"]
            for direction in ("forward", "reverse"):
                self.assertEqual(fn[direction]["replay"], "ACCEPTED")
            for binary, triple in [(base, "aarch64"), (head, "amdgcn")]:
                binary.write_text(f"""#!/bin/sh\ncat <<'END'\n  target triple = "{triple}"\n""" + BODY + "END\n")
            self.assertEqual(run("mismatch"), {"UNSUPPORTED": 2})
            head.write_text("#!/bin/sh\nexit 1\n")
            self.assertEqual(run("failure"), {"COMPILATION_FAILURE": 2})
