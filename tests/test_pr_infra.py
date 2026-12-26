"""Local regressions for PR selection, extraction and reporting."""
from pathlib import Path
import subprocess
import tempfile
from unittest.mock import patch
import unittest

from tests import test_live_pr
from tests.test_live_pr import FILE, MIR, PR, gisel, live_ir, live_pr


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


class Snapshots(unittest.TestCase):
    def metadata(self, header, page=None, again=None):
        with patch.object(gisel, "github", side_effect=[header, page, again or header]):
            return live_pr.inspect("5", None, None, "0"*40)

    def test_p042_incomplete_pr_header(self):
        for header in (None, {}, dict(PR, head=None), dict(PR, base={}), dict(PR, changed_files="1")):
            row = self.metadata(header)
            self.assertEqual((row["status"], row["stage"]), ("TOOL_ERROR", "metadata"))

    def test_p043_invalid_file_page(self):
        for page in (None, {}, [None], [{}], [dict(FILE, filename=None)], [dict(FILE, status="renamed")]):
            row = self.metadata(PR, page)
            self.assertEqual((row["status"], row["stage"]), ("TOOL_ERROR", "metadata"))

    def test_p044_duplicate_page_entries(self):
        header = dict(PR, changed_files=2)
        with patch.object(gisel, "github", side_effect=[header, [FILE, FILE], header]):
            with self.assertRaisesRegex(ValueError, "duplicate"):
                gisel.pr_files("5", {})

    def test_p045_count_drift(self):
        with patch.object(gisel, "github", side_effect=[PR, [FILE], dict(PR, changed_files=2)]):
            with self.assertRaisesRegex(ValueError, "changing PR"):
                gisel.pr_files("5", {})

    def test_p046_incomplete_comparison(self):
        for data in (None, {}, dict(merge_base_commit=None), dict(merge_base_commit=dict(sha=1))):
            with patch.object(gisel, "github", side_effect=[PR, [FILE], PR, data]):
                row = live_pr.inspect("5", None, None, "0"*40)
                self.assertEqual((row["status"], row["stage"]), ("TOOL_ERROR", "patch"))

    def test_p047_renamed_pass(self):
        entry = dict(filename="llvm/lib/CodeGen/GlobalISel/Other.cpp", status="renamed",
                     previous_filename="llvm/lib/CodeGen/GlobalISel/IRTranslator.cpp")
        report = {}
        with patch.object(gisel, "github", side_effect=[PR, [entry], PR]):
            gisel.pr_files("5", report)
        self.assertEqual(report["passHints"], ["ir-translator"])

    def test_p048_git_line_separators(self):
        for char in ("\f", "\v", "\u2028", "\u0085"):
            before = "; comment" + char + "+hidden"
            after = "; changed" + char + "-hidden"
            raw = f"diff --git a/t b/t\nindex 123..abc\n@@ -1 +1 @@\n-{before}\n+{after}\n"
            with patch.object(live_pr, "git", return_value=raw.encode()):
                item, = live_pr.patch_changes(["diff"], "start", "end", ["t"])
            self.assertEqual((item["additions"], item["deletions"]), (1, 1))
            self.assertEqual(live_pr.file_changes(item, after)[2], [(None, before)])

    def test_p049_repaired_embedded_target(self):
        text = MIR.replace("---\n", '--- |\n  target triple = "aarch64"\n...\n---\n')
        old = text.replace("  target triple", "target triple")
        row, = analyze(text, old)
        self.assertIn("obligation", row["functions"]["identity"])
        self.assertEqual(analyze(old, text)[0]["status"], "UNSUPPORTED")


class Application(unittest.TestCase):
    def setUp(self):
        import contextlib
        import compilers
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "alan li")
        self.git("config", "user.email", "me@alanli.org")
        self.base = self.commit("old\n")
        self.head = self.commit("new  \n")
        self.enterContext(patch.object(live_pr, "fetch_lock", contextlib.nullcontext))
        self.enterContext(patch.object(compilers, "REPO", self.root))
        self.enterContext(patch.object(gisel, "github", return_value=dict(merge_base_commit=dict(sha=self.base))))
        self.git("remote", "add", "origin", self.root.as_uri())

    def git(self, *args):
        return subprocess.check_output(["git", "-C", self.root, *args]).decode().strip()

    def commit(self, content):
        (self.root/"t").write_text(content)
        self.git("add", "t")
        self.git("commit", "-qm", "fixture")
        return self.git("rev-parse", "HEAD")

    def apply(self):
        report = dict(pr=5, main=self.base, base=self.base, head=self.head)
        rows = live_pr.apply_patch(report, [dict(filename="t", status="modified")], self.root)
        return report, rows

    def test_p050_fatal_apply_error(self):
        real = live_pr.git

        def fail(*args, **kwargs):
            if "apply" in args:
                raise subprocess.CalledProcessError(128, args, stderr=b"fatal: cannot write index")
            return real(*args, **kwargs)

        with patch.object(live_pr, "git", side_effect=fail), self.assertRaises(subprocess.CalledProcessError):
            self.apply()

    def test_p051_git_diff_prefix(self):
        self.git("config", "diff.noprefix", "true")
        report, rows = self.apply()
        self.assertEqual(report.get("patchedTree"), self.git("rev-parse", "HEAD^{tree}"))
        self.assertEqual(rows[0]["additions"], 1)

    def test_p052_whitespace_rewrite(self):
        self.git("config", "apply.whitespace", "fix")
        report, _ = self.apply()
        self.assertEqual(report["patchedTree"], self.git("rev-parse", "HEAD^{tree}"))
