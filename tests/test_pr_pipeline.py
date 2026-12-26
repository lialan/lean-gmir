"""Local regressions for PR replay, discovery and extraction."""
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tests.test_pr_infra import FILE, MIR, PR, gisel, live_ir, live_pr, test_live_pr
import live_checks


class GTests(unittest.TestCase):
    path = "llvm/unittests/CodeGen/GlobalISel/LegalizerTest.cpp"
    basic = "TEST_F(A, B) {\n  EXPECT_EQ(1, 2);\n}\n"
    ok = b"[ RUN      ] A.B\n[       OK ] A.B (0 ms)\n"

    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.root = Path(d.name)
        self.tool = self.enterContext(patch.object(live_ir, "trusted_tool", return_value={"path": "tool"}))
        self.proc = self.enterContext(patch("live_checks.subprocess.run",
            return_value=subprocess.CompletedProcess([], 0, self.ok, b"")))

    def inspect(self, text, old="", path=None):
        item = dict(test_live_pr.Frontend.change(old, text), filename=path or self.path)
        def apply(report, files, directory):
            report.update(pr=1, patchedTree="rev")
            return files
        with patch.object(gisel, "pr_files", return_value=[item]), \
                patch.object(live_pr, "apply_patch", apply), patch.object(live_pr, "git", return_value=text.encode()):
            return live_pr.inspect("1", self.root, None, "main", tools={})["runs"]

    def passes(self, text, old="", path=None):
        row, = self.inspect(text, old, path)
        self.assertEqual(row["regression"], "PASSED")
        self.assertEqual(row["status"], "SKIPPED")
        self.assertIn("--gtest_filter=A.B", self.proc.call_args.args[0])

    def test_p301_free_test(self):
        self.passes(self.basic.replace("TEST_F", "TEST"))

    def test_p302_call_lowering_unit(self):
        self.passes(self.basic, path=self.path.replace("LegalizerTest", "CallLowering"))

    def test_p303_multiline_argument(self):
        self.passes(self.basic.replace("A, B", "A,\n       B"))

    def test_p304_declaration_trivia(self):
        self.passes(self.basic.replace("TEST_F(A, B)", "  TEST_F ( A /*fixture*/, B )"))

    def test_p305_separate_brace(self):
        self.passes(self.basic.replace(") {", ")\n{"))

    def test_p306_body_only_edit(self):
        self.passes(self.basic, self.basic.replace("1, 2", "1, 1"))

    def test_p307_deleted_assertion(self):
        self.passes(self.basic, self.basic.replace("  EXPECT", "  ASSERT_TRUE(false);\n  EXPECT"))

    def test_p308_raw_string_example(self):
        self.assertFalse(self.inspect('const char *s = R"test(\n' + self.basic + ')test";\n'))

    def test_p309_block_comment_example(self):
        self.assertFalse(self.inspect("/* example\n" + self.basic + "*/\n"))

    def test_p310_nested_body_ownership(self):
        source = self.basic + 'TEST_F(A, C) { }\n'
        source = source.replace("  EXPECT", '  if (f()) { print("}"); }\n  EXPECT')
        self.passes(source, source.replace("1, 2", "1, 0"))

    def test_p311_multiple_hunks_same_case(self):
        text = self.basic.replace("  EXPECT", "  f();\n" + "  g();\n"*12 + "  EXPECT")
        self.passes(text, text.replace("f()", "h()").replace("1, 2", "1, 0"))
        self.proc.assert_called_once()

    def test_p312_amd_fixture_backend(self):
        report = dict(pr=1, patchedTree="a"*40, runs=[])
        item = dict(filename=self.path, patch="+TEST_F(AMDGPUGISelMITest, B) {")
        with patch("compilers.sandbox", return_value=[]), patch("compilers.compiler", return_value=Path(__file__)) as build:
            live_checks.unit_tests(item, report, self.root)
        self.assertEqual(build.call_args.args[1], "AMDGPU")

    def failed(self, stdout):
        self.proc.return_value = subprocess.CompletedProcess([], 0, stdout, b"")
        row, = self.inspect(self.basic)
        self.assertEqual(row["status"], "TOOL_ERROR")
        self.assertNotIn("regression", row)

    def test_p313_unstarted(self):
        self.failed(self.ok.split(b"\n", 1)[1])

    def test_p314_embedded_ok_text(self):
        self.failed(self.ok.replace(b"[       OK", b"diagnostic: [       OK"))

    def test_p315_duplicate_execution(self):
        self.failed(self.ok*2)

    def test_p316_skipped_with_output(self):
        self.failed(self.ok + b"[  SKIPPED ] A.B (0 ms)\n")

    def test_p317_no_timing(self):
        self.proc.return_value = subprocess.CompletedProcess([], 0, self.ok.replace(b" (0 ms)", b""), b"")
        self.passes(self.basic)

    def test_p318_unexpected_case(self):
        self.failed(self.ok + self.ok.replace(b"A.B", b"A.C"))

    def test_p319_inverted_transcript(self):
        self.failed(b"\n".join(reversed(self.ok.splitlines())))

    def test_p320_duplicate_case_log(self):
        a, = self.inspect(self.basic)
        b, = self.inspect(self.basic, path=self.path.replace("Legalizer", "MachineIRBuilder"))
        self.assertNotEqual(a["log"], b["log"])
