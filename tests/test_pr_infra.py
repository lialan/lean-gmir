"""Local regressions for PR selection, extraction and reporting."""
import unittest

from tests import test_live_pr
from tests.test_live_pr import FILE, MIR, gisel, live_ir, live_pr


def analyze(text, old=None):
    item = FILE if old is None else test_live_pr.Frontend.change(old, text)
    return list(live_pr.analyze(item, text, None, {}))


def selected(old, new):
    lines = live_pr.changed_lines(test_live_pr.Frontend.change(old, new), new)
    return list(live_ir.selected(live_ir.definitions(new), lines))


class Incremental(unittest.TestCase):
    def test_p037_vscale_module_edit(self):
        command = MIR.splitlines()[0]
        doc = """---
name: identity
tracksRegLiveness: true
body: |
  bb.0:
    liveins: $x0
    ; CHECK-LABEL: name: identity
    ; CHECK: liveins: $x0
    ; CHECK-NEXT: {{  $}}
    ; CHECK-NEXT: [[X:%[0-9]+]]:_(i64) = COPY $x0
    ; CHECK-NEXT: [[S:%[0-9]+]]:_(i64) = G_VSCALE i64 9
    ; CHECK-NEXT: [[R:%[0-9]+]]:_(i64) = G_SUB [[X]], [[S]]
    ; CHECK-NEXT: $x0 = COPY [[R]](i64)
    ; CHECK-NEXT: RET_ReallyLR implicit $x0
    %0:_(i64) = COPY $x0
    %1:_(i64) = G_VSCALE i64 9
    %2:_(i64) = G_SUB %0, %1
    $x0 = COPY %2
    RET_ReallyLR implicit $x0
...
"""
        module = "--- |\n  define void @identity() vscale_range(1,16) { ret void }\n"
        module += "  define void @other() { ret void }\n...\n"
        old = command + "\n" + module + doc + doc.replace("identity", "other")
        changed = old.replace("1,16", "1,8")
        for text in (changed, old.replace(" vscale_range(1,16)", ""), old.replace(module, "")):
            row, = analyze(text, old)
            self.assertEqual(list(row["functions"]), ["identity"])
        self.assertEqual(analyze(changed, old)[0]["functions"]["identity"]["boundary"]["vscaleRange"], [1, 8])
        mixed = changed.replace("name: other\n    ; CHECK:", "name: other\n    ; CHECK: ")
        self.assertEqual(set(analyze(mixed, old)[0]["functions"]), {"identity", "other"})
        self.assertFalse(analyze(old.replace("--- |", "--- |2"), old)[0]["functions"])
        self.assertIn("identity", analyze(old.replace("1,16", "1,foo"), old)[0]["functions"])

    def test_p038_quoted_machine_names(self):
        doc = MIR.split("\n", 1)[1]
        for name in ("a:b", "a+b", "a@b", "f(1)", "a #b", "it's", "a#b"):
            quoted = "'" + name.replace("'", "''") + "' # fn"
            text = doc.replace("name: identity", "name: " + quoted, 1) + doc
            self.assertEqual(list(gisel.functions(text, "dump")), [name, "identity"])
        for bad in ("'identity'", "'it’s' extra", "'broken", "'it\'s'", "''"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                gisel.functions(doc.replace("name: identity", "name: " + bad, 1) + doc, "dump")

    def test_p039_attached_metadata(self):
        old = ("define void @a() {\n call void @foo(), !prof !0\n ret void\n}\n"
               "define void @b() { ret void } ; !0\ndeclare void @foo()\n"
               '!0 = !{!"branch_weights", i32 9}\n!1 = !{!"other"}\n')
        self.assertEqual(selected(old, old.replace("i32 9", "i32 2")), ["a"])
        self.assertEqual(selected(old, old.replace("other", "unused")), [])
        cycle = old.replace('!"branch_weights"', "!2") + "!2 = distinct !{!0, i32 1}\n"
        self.assertEqual(selected(cycle, cycle.replace("i32 1", "i32 2")), ["a"])
        self.assertEqual(selected(old, old + "!llvm.module.flags = !{!1}\n"), ["a", "b"])
        for bad in (old + "!0 = !{}\n", old.replace("9}", "9]"), old.replace("9}", "9")):
            with self.assertRaises(ValueError):
                selected(old, bad)

    def test_p040_label_spacing(self):
        base = analyze(MIR)[0]["functions"]
        for gap in ("   ", "\t", " \t"):
            text = MIR.replace("LABEL: name: ", "LABEL: name:" + gap)
            self.assertEqual(analyze(text)[0]["functions"], base)
        for label in ("name:identity", "name: identity2", "name: ident.*"):
            text = MIR.replace("LABEL: name: identity", "LABEL: " + label)
            self.assertEqual(analyze(text)[0]["functions"]["identity"]["status"], "UNSUPPORTED")

    def test_p041_mir_stream(self):
        base = analyze(MIR)[0]["functions"]
        for flag in ("--o -", "-o=-", "--o=-", "-simplify-mir -o -", "-x=mir -o -", "-x mir -o -"):
            self.assertEqual(analyze(MIR.replace("-o -", flag))[0]["functions"], base)
        for flag in ("-o /dev/null", "-o out", "-o - --o=-", "-x ir", "-x mir -x=mir",
                     "-simplify-mir=0", "-simplify-mir -simplify-mir"):
            bad, good = analyze(MIR.splitlines()[0].replace("-o -", flag) + "\n" + MIR)
            self.assertEqual(bad["status"], "UNSUPPORTED")
            self.assertEqual(good["functions"], base)
        with self.assertRaises(ValueError):
            gisel.options("llc -x=mir %s -run-pass=legalizer", mir=True)
