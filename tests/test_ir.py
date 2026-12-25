import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"integration"))
import gisel
import ir
from mir import read_rewrite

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

    def test_layout_tokens(self):
        source = ('target datalayout="e-i64:64" source_filename = "input.ll" target\t/* ABI */ datalayout\n'
                  '= "e-i64:32" ; target datalayout = "e-i64:64"\n')
        self.assertEqual(gisel.target_fields(source)["layout"], "e-i64:32")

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
                item = json.loads((d/expected/"report.json").read_text())["functions"]["addresses"]
                for key in ("forward", "reverse"):
                    self.assertEqual(item[key]["status"], expected)
                    self.assertEqual(item[key]["replay"], "ACCEPTED")

    def test_vector_index_width(self):
        source = "define i32 @lane(i32 %x) {\n  ret i32 %x\n}\n"
        target = dict(triple="aarch64", layout="e-i64:64")
        body = """bb.0:
%0:_(i32) = COPY $w0
%1:_(<2 x i32>) = G_BUILD_VECTOR %0, %0
%2:_(i32) = G_CONSTANT i32 0
%3:_(i32) = G_EXTRACT_VECTOR_ELT %1, %2(i32)
$w0 = COPY %3(i32)
RET_ReallyLR implicit $w0"""
        result = gisel.validate_functions(source, target, {"lane": body.splitlines()}, None)
        self.assertEqual(result["lane"]["status"], "UNSUPPORTED")
        self.assertIn("vector index", result["lane"]["reason"])

    def test_aggregate(self):
        signature, _, _ = gisel.computation(gisel.functions(DUMP, "ir-translator")["addresses"])
        target = dict(triple="aarch64", layout="e-i64:64")
        source = IR.replace("i32,", "{i8, [3 x i64]},").replace("i64 3", "i64 1, i32 1, i64 -1")
        definition = ir.definitions(source)["addresses"]
        self.assertIn("i64 32", ir.reference(definition, signature, target))
        override = dict(target, layout="e-i64:32-i0064:064:128")
        self.assertIn("i64 32", ir.reference(definition, signature, override))
        for layout in ("e-i064:64:32", "e-i064:256", "e-a0:128", "e-i064:64:32-i64:64",
                       "e-p:32:32:16-p:64:64", "e-p0:32:32:32:64-p:64:64", "e-p:64:64-p0:64:32",
                       "e-a0:0:0", "e-a1:0:64", r"e-i64:64-\70:32:32", r"e-i64:64-\45", r"e-i64:64-\\6964:32"):
            with self.subTest(layout=layout), self.assertRaises(gisel.Unsupported):
                ir.reference(definition, signature, dict(target, layout=layout))
        for mutation in [source.replace("i32 1", "i32 2"), source.replace("i64 -1", "i64 %oops"),
                         source.replace("i64 1", "i64 undef"), source.replace("ptr> %p)", "ptr> %p, i32 %x)")]:
            with self.assertRaises(gisel.Unsupported):
                ir.reference(ir.definitions(mutation)["addresses"], signature, target)
        with self.assertRaises(gisel.Unsupported):
            ir.reference(definition, signature, dict(target, layout="e-p:32:32"))

    def test_integer(self):
        source = """define i32 @example(i32 %x) {
          %a = add nsw i32 %x, 4
          ret i32 %a
        }"""
        signature = ("RET_ReallyLR implicit $w0", [("$w0","i32")], [("$w0","i32")])
        ref = ir.reference(ir.definitions(source)["example"], signature,
                           dict(triple="aarch64", layout="e-i64:64"))
        self.assertIn("nsw G_ADD", ref)
        read_rewrite("inputs %in0:_(i32)\n"+ref+"=>\n"+ref)

    def test_extensions(self):
        signature = ("RET_ReallyLR implicit $x0", [("$w0","i32")], [("$x0","i64")])
        target = dict(triple="aarch64", layout="e-i64:64")
        for op in ("sext", "zext"):
            source = f"""define i64 @f(i32 %x) {{
              %a = {op} i32 %x to i64
              ret i64 %a
            }}"""
            self.assertIn(f"G_{op.upper()} %in0", ir.reference(ir.definitions(source)["f"], signature, target))
            with self.assertRaises(gisel.Unsupported):
                ir.reference(ir.definitions(source.replace("to i64", "to i16"))["f"], signature, target)

    def test_splat(self):
        signature, _, _ = gisel.computation(gisel.functions(DUMP, "ir-translator")["addresses"])
        source = IR.replace("i64 3", "<vscale x 2 x i64> splat (i64 3)")
        target = dict(triple="aarch64", layout="e-i64:64")
        ref = ir.reference(ir.definitions(source)["addresses"], signature, target)
        self.assertIn("G_SPLAT_VECTOR i64 12", ref)
        with self.assertRaises(gisel.Unsupported):
            ir.reference(ir.definitions(source.replace("x 2 x i64", "x 4 x i64"))["addresses"], signature, target)

        seed = """%0:_(<vscale x 2 x i64>) = G_IMPLICIT_DEF
%1:_(i64) = G_CONSTANT i64 -1
%2:_(i64) = G_CONSTANT i64 0
%3:_(<vscale x 2 x i64>) = G_INSERT_VECTOR_ELT %0, %1(i64), %2(i64)
%4:_(i64) = G_EXTRACT_VECTOR_ELT %3(<vscale x 2 x i64>), %2(i64)"""
        self.assertEqual(ir.fold_insert_extract(seed.splitlines()), ["%4:_(i64) = G_CONSTANT i64 -1"])
        with self.assertRaises(gisel.Unsupported):
            ir.fold_insert_extract(seed.splitlines()+["%5:_(<vscale x 2 x i64>) = COPY %3"])
        for bad in [seed.replace("i64 0", "i64 1"), seed.replace("i64>), %2", "i64>), %1")]:
            self.assertEqual(ir.fold_insert_extract(bad.splitlines()), bad.splitlines())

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
