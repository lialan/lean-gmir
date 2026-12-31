import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from region_fixtures import module, pairs
from gmir_cli import gmir
from region_fixtures import BIN

TARGET = """--- |
  target triple = "{}"
  define void @f() {{
    unreachable
  }}
...
---
name: f
body: |
  bb.1:
    %0:_(i32) = G_IMPLICIT_DEF
...
"""


class Review(unittest.TestCase):
    def test_report(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            test = d/"input.ll"
            test.write_text("; RUN: llc -global-isel -mtriple=amdgcn-amd-amdhsa -mcpu=gfx900 -stop-before=legalizer %s\n")
            base, head = d/"base", d/"head"
            before, after = [module({"f": body}).replace("legalized:       true", "legalized:       false")
                             for body in pairs()["two_adjacent"]]
            for path, text in [(base, before), (head, after)]:
                path.write_text("#!/bin/sh\ncat <<'END'\n" + text + "END\n")
                path.chmod(0o755)

            def run(dest):
                output = subprocess.check_output(
                    [BIN, "review", test, "--base-llc", base, "--head-llc", head,
                     "--output", d/dest], text=True)
                return json.loads(output)["counts"]

            self.assertEqual(run("result"), {"PROVED": 1})
            report = json.loads((d/"result/report.json").read_text())
            fn = report["runs"][0]["functions"]["f"]
            self.assertEqual((fn["basis"], fn["forwardStatus"], fn["reverse"]["status"]), ("two-function-theorems", "PROVED", "PROVED"))
            head.write_text("#!/bin/sh\nexit 1\n")
            self.assertEqual(run("failure"), {"COMPILATION_FAILURE": 1})

    def test_two_targets(self):
        """A pair for two targets has no claim."""
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            sides = d/"old.mir", d/"new.mir"
            for path, triple in zip(sides, ("aarch64", "amdgcn")):
                path.write_text(TARGET.format(triple))
            result = gmir("diff", *sides, "--forward", "--output", d/"out")
            self.assertEqual((result.returncode, json.loads(result.stdout)["counts"]), (0, {"UNSUPPORTED": 1}), result.stderr)

    def test_pass_needs_the_pinned_compiler(self):
        """The pairing of a pass is only known for the compiler that writes the pass log."""
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            test, llc = d/"case.mir", d/"llc"
            test.write_text("# RUN: llc -run-pass=legalizer %s | FileCheck %s\n" + TARGET.format("aarch64"))
            llc.write_text("#!/bin/sh\nexit 1\n")
            llc.chmod(0o755)
            result = gmir("pass", test, "--llc", llc, "--output", d/"result")
            self.assertEqual(result.returncode, 2, result.stdout)
            self.assertIn("native --llc must be the local mir-llc", result.stderr)
            self.assertFalse((d/"result").exists())
