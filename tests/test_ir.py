import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"integration"))
import gisel
import native_report

IR = """define <vscale x 2 x ptr> @addresses(<vscale x 2 x ptr> %p) {
  %d = getelementptr i32, <vscale x 2 x ptr> %p, i64 3
  ret <vscale x 2 x ptr> %d
}
"""
DUMP = """--- |
  target triple = "aarch64"
  target datalayout = "e-i64:64"
...
---
name: addresses
legalized: false
regBankSelected: false
selected: false
failedISel: false
body: |
  bb.0:
    %0:_(<vscale x 2 x p0>) = COPY $z0
    %1:_(i64) = G_CONSTANT i64 12
    %2:_(<vscale x 2 x i64>) = G_SPLAT_VECTOR %1(i64)
    %3:_(<vscale x 2 x p0>) = G_PTR_ADD %0, %2
    $z0 = COPY %3(<vscale x 2 x p0>)
    RET_ReallyLR implicit $z0
...
"""


class Translation(unittest.TestCase):
    def test_stride(self):
        self.check_stride(IR, DUMP, [(12, "PROVED"), (16, "REFUTED")])

    def test_decimal_width_stride(self):
        for layout in ("e-i064:64", "e-i64:64-a0:0:64", "e-i064:256-i64:64"):
            with self.subTest(layout=layout):
                self.check_struct_stride(layout, [(12, "REFUTED"), (16, "PROVED")])

    def test_escaped_width_stride(self):
        self.check_struct_stride(r"e-i064:64-\6964:32", [(12, "PROVED"), (16, "REFUTED")])

    def test_last_layout_stride(self):
        declarations = 'target datalayout = "e-i064:64-\\6964:32"\ntarget datalayout="e-i64:64"'
        self.check_struct_declarations(declarations, [(12, "REFUTED"), (16, "PROVED")])

    def test_paired_stars_in_layout_comment(self):
        source = 'target datalayout="e-i64:64"\n/***/ target datalayout="e-i64:32" /* */'
        self.check_struct_declarations(source, [(12, "REFUTED"), (16, "PROVED")])

    def test_equivalent_target_spellings(self):
        source = 'target datalayout="e-\\6964:64"\n' + IR
        self.check_stride(source, DUMP.replace("--- |", "---  |"), [(12, "PROVED"), (16, "REFUTED")])
        self.assertEqual(gisel.target_fields(r'target datalayout="e-\\6964:32"')["layout"], r"e-\6964:32")
        with self.assertRaisesRegex(ValueError, "YAML block form"):
            gisel.target_fields(DUMP.replace("--- |", "--- >"))

    def test_overridden_pointer_stride(self):
        layout = r"e-i64:64-\70:32:32-p:64:64"
        self.check_stride(f'target datalayout = "{layout}"\n' + IR, DUMP.replace("e-i64:64", layout),
                          [(12, "PROVED"), (16, "REFUTED")])

    def check_struct_stride(self, layout, cases):
        self.check_struct_declarations(f'target datalayout = "{layout}"', cases)

    def check_struct_declarations(self, declarations, cases):
        source = declarations + "\n" + IR.replace("i32,", "{i8, i64},").replace("i64 3", "i64 1")
        dump = DUMP.replace('target datalayout = "e-i64:64"', declarations.replace("\n", "\n  "))
        self.check_stride(source, dump, cases)

    def check_stride(self, ir_text, mir_text, cases):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            source, dump = d/"test.ll", d/"test.mir"
            source.write_text(ir_text)
            for offset, expected in cases:
                dump.write_text(mir_text.replace("i64 12", f"i64 {offset}"))
                result = subprocess.check_output([gisel.BIN, "validate", source, dump,
                                                  "--output", d/expected])
                self.assertEqual(json.loads(result)["counts"], {expected: 1})
                item = native_report.functions(d/expected)["addresses"]
                for key in ("forward", "reverse"):
                    self.assertEqual(item[key]["status"], expected)
                    self.assertEqual(item[key]["replay"], "ACCEPTED")

    def test_base_failure(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            test, base, head = d/"test.ll", d/"base", d/"head"
            test.write_text("; RUN: llc -global-isel -stop-after=ir-translator "
                            "-pass-remarks-missed='gisel*' %s -o -\n" + IR)
            base.write_text("#!/bin/sh\nexit 1\n")
            head.write_text("#!/bin/sh\ncat <<'END'\n" + DUMP + "END\n")
            base.chmod(0o755)
            head.chmod(0o755)
            result = json.loads(subprocess.check_output(
                [gisel.BIN, "review", test, "--base-llc", base, "--head-llc", head, "--output", d/"out"]))
            self.assertEqual(result["counts"], {"COMPILATION_FAILURE": 1})
            self.assertEqual(result["validationCounts"], {"PROVED": 1})
            report = json.loads((d/"out/report.json").read_text())
            self.assertEqual(report["validationCounts"], result["validationCounts"])
            item = report["runs"][0]["validation"]["addresses"]
            for direction in ("forward", "reverse"):
                self.assertEqual(item[direction]["replay"], "ACCEPTED")
