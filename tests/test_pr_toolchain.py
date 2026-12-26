"""Regression tests for pinned compiler pairs and their diagnostic evidence."""
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tests.test_live_pr import gisel, live_ir
if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check
import compilers
import live_checks
from worker import HEADER


def result(code=0, output=b"dump", errors=b""):
    return subprocess.CompletedProcess([], code, output, errors)


class CompilerIdentity(unittest.TestCase):
    pin = HEADER["llvm"]

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(patch.object(compilers, "CACHE", self.root))

    def tool(self, tool, revision, llvm="24.0.0"):
        path = self.root/tool
        path.write_text(f"#!/bin/sh\necho '  LLVM version {llvm}-gmir-{revision}'\n")
        path.chmod(0o700)
        return dict(path=str(path), sha256=gisel.sha(path))

    def test_explicit_pair_checks_both_pr_revisions(self):
        other = "b"*40
        pair = dict(base=self.tool("llc-base", self.pin), head=self.tool("llc-head", self.pin))
        report = dict(base=self.pin, head=other, compilers=pair, source="base llc vs head llc")
        with patch.object(gisel, "pr_files", return_value=[]), self.assertRaisesRegex(ValueError, other):
            list(gisel.inputs(["123"], report, verify_pair=True))
        self.assertTrue(pair["base"]["version"].endswith(self.pin))

    def test_two_distinct_source_objects(self):
        other = "a"*40
        tools = {self.pin: {"AArch64": self.tool("base", self.pin)},
                 other: {"AArch64": self.tool("after", other)}}
        report = dict(main=self.pin, patchedTree=other, _tools=tools)
        pair = live_ir.builds(report, "AArch64", self.root)
        self.assertTrue(pair["main"]["version"].endswith(self.pin))
        self.assertTrue(pair["patchedTree"]["version"].endswith(other))

    def test_relabelled_compiler_with_correct_hash(self):
        entry = self.tool("llc", "b"*40)
        report = dict(_tools={self.pin: {"X86": entry}})
        with self.assertRaisesRegex(ValueError, self.pin):
            live_ir.trusted_tool(report, self.pin, "X86")

    def test_same_path_rebuilt(self):
        self.tool("llc", self.pin)
        self.tool("FileCheck", self.pin)
        compilers.local_manifest(self.pin, ["ARM"], self.root)
        self.tool("FileCheck", "c"*40)
        with self.assertRaisesRegex(ValueError, "expected LLVM build"):
            compilers.local_manifest(self.pin, ["ARM"], self.root)

    def test_system_version_has_no_identity(self):
        with patch.object(subprocess, "run", return_value=result(output=b"Homebrew LLVM version 23.1.4\n")), \
                self.assertRaisesRegex(ValueError, self.pin):
            compilers.version(self.root/"llc", "hash", self.pin)

    def test_filecheck_from_another_build(self):
        self.tool("llc", self.pin)
        self.tool("FileCheck", self.pin, "23.1.4")
        with self.assertRaisesRegex(ValueError, "versions differ"):
            compilers.local_manifest(self.pin, ["ARM"], self.root)

    def test_git_archive_and_single_ninja_graph(self):
        real_run = subprocess.run
        calls = []

        def execute(argv, **kw):
            if argv[-1] == "--version":
                return real_run(argv, **kw)
            calls.append(argv)
            if argv[0] == "ninja":
                dest = kw["cwd"]/"out"/"bin"
                dest.mkdir(parents=True)
                for tool in ("llc", "FileCheck"):
                    self.tool(tool, self.pin)
                    (self.root/tool).rename(dest/tool)
            return result()
        with patch.object(compilers, "git") as git, patch.object(subprocess, "run", side_effect=execute):
            tools = compilers.local_build(self.pin, ["ARM", "Mips"], 2)
            self.assertEqual(tools, compilers.local_build(self.pin, ["ARM", "Mips"], 2))
        git.assert_called_once()
        self.assertEqual(git.call_args.args[3:], (self.pin, *compilers.SOURCES))
        self.assertIn("-DLLVM_VERSION_SUFFIX=-gmir-" + self.pin, calls[1])
        self.assertIn("-DLLVM_TARGETS_TO_BUILD=ARM;Mips", calls[1])
        self.assertEqual(calls[2][-2:], ["llc", "FileCheck"])
        self.assertEqual(len(calls), 3)
        self.assertEqual(tools["ARM"], tools["Mips"])
        self.assertTrue(Path(tools["FileCheck"]["path"]).is_file())

    def test_changed_cached_tool_is_not_executed(self):
        self.tool("llc", self.pin)
        self.tool("FileCheck", self.pin)
        expected = compilers.local_manifest(self.pin, ["Mips"], self.root)
        (self.root/"FileCheck").write_bytes(b"changed")
        with patch.object(subprocess, "run") as launch, self.assertRaisesRegex(ValueError, "changed LLVM cache"):
            compilers.local_manifest(self.pin, ["Mips"], self.root, expected=expected)
        launch.assert_not_called()

    def test_invalid_object_and_backend_before_archive(self):
        for rev, targets in (("HEAD", ["ARM"]), (self.pin, ["ARM;X86"])):
            with self.subTest(rev=rev), patch.object(compilers, "git") as git, self.assertRaises(ValueError):
                compilers.local_build(rev, targets, 2)
            git.assert_not_called()


class DiagnosticFailures(unittest.TestCase):
    cmd = "llc -mtriple=aarch64 -run-pass=reg-bank-select %s -o - | FileCheck %s"
    absent = result(1, b"", b"/bin/llc: error: run-pass reg-bank-select is not registered.\n")
    bad_mir = result(1, b"", b"error: t.mir:10:14: unknown register name 'r4'\n")

    def diagnostic(self, *events, cmd=None, extra=None):
        run = dict(command=cmd or self.cmd, status="UNSUPPORTED", reason="unsupported snapshot", **(extra or {}))
        report = dict(patchedTree="tree", _tools={"tree": {"AArch64": {}, "FileCheck": {}}})
        with patch.object(live_ir, "trusted_tool", side_effect=lambda r, rev, t: dict(path="/tools/"+t)), \
                patch.object(subprocess, "run", side_effect=events) as invoke:
            live_checks.snapshot_test(report, run, Path("t.mir"))
        self.calls = invoke.call_args_list
        return run

    def test_first_attempt_unchanged(self):
        row = self.diagnostic(result(), result(), extra={"passCompatibility": {}, "failureKind": "LLC_ERROR"})
        self.assertNotIn("passCompatibility", row)
        self.assertNotIn("failureKind", row)
        self.assertEqual(row["regression"], "PASSED")
        self.assertEqual(len(self.calls), 2)

    def test_retry_only_the_pass_and_keep_original(self):
        row = self.diagnostic(self.absent, result(output=b"second"), result())
        first, second, check = self.calls
        self.assertEqual(row["command"], self.cmd)
        self.assertEqual(row["status"], "UNSUPPORTED")
        self.assertEqual(row["passCompatibility"]["used"], "regbankselect")
        self.assertEqual(second.args[0], [arg.replace("reg-bank-select", "regbankselect") for arg in first.args[0]])
        self.assertEqual(check.kwargs["input"], b"second")
        self.assertEqual(row["fileCheckInputSHA256"], hashlib.sha256(b"second").hexdigest())

    def test_reverse_spelling_separate_argument(self):
        missing = result(1, b"", b"llc: error: run-pass regbankselect is not registered.")
        row = self.diagnostic(missing, result(), result(), cmd=self.cmd.replace("=reg-bank-select", " regbankselect"))
        self.assertIn("reg-bank-select", row["argv"])
        self.assertEqual(row["regression"], "PASSED")

    def test_stop_boundary_in_paired_capture(self):
        missing = result(1, b"", b'LLVM ERROR: "reg-bank-select" pass is not registered.\n')
        with tempfile.TemporaryDirectory() as d, patch.object(subprocess, "run", side_effect=[missing, result()]):
            info, _ = gisel.compile_side("llc", [], Path("x.ll"), "reg-bank-select", Path(d)/"test.mir")
        self.assertIn("-stop-before=regbankselect", info["argv"])
        self.assertEqual(info["passCompatibility"]["requested"], "reg-bank-select")

    def test_mir_parse_after_alias(self):
        row = self.diagnostic(self.absent, self.bad_mir)
        self.assertEqual(row["failureKind"], "MIR_PARSE")
        self.assertIn("r4", row["reason"])
        self.assertNotIn("fileCheckExit", row)
        self.assertEqual(len(self.calls), 2)

    def test_no_alias_loop(self):
        row = self.diagnostic(self.absent, self.absent)
        self.assertEqual(row["failureKind"], "TOOLCHAIN")
        self.assertEqual(len(self.calls), 2)

    def test_no_retry_for_other_errors_or_pipelines(self):
        for option, negative, event in (("-run-pass=reg-bank-select", True, self.absent),
                                        ("-run-pass=reg-bank-select,foo", False, self.absent),
                                        ("-stop-after=amdgpu-reg-bank-select", False, self.absent),
                                        ("-run-pass=reg-bank-select", False, self.bad_mir),
                                        ("-run-pass=reg-bank-select", False, result(-9))):
            with self.subTest(option=option), patch.object(subprocess, "run", return_value=event) as proc:
                self.assertIs(gisel.run_compatible(["llc", option], {}, negative=negative), event)
                proc.assert_called_once()

    def test_filecheck_exit_codes(self):
        for code, kind in ((1, "FILECHECK_MISMATCH"), (2, "FILECHECK_ERROR"), (-9, "FILECHECK_ERROR")):
            row = self.diagnostic(result(), result(code))
            self.assertEqual((row["failureKind"], row["status"]), (kind, "TOOL_ERROR"))
            self.assertNotIn("regression", row)

    def test_diagnostic_failure_preserves_build_error(self):
        row = self.diagnostic(result(), result(1), extra=dict(stage="build", failureKind="TOOLCHAIN"))
        self.assertEqual(row["stage"], "build")
        self.assertEqual(row["failureKind"], "TOOLCHAIN")
        self.assertEqual(row["diagnosticFailureKind"], "FILECHECK_MISMATCH")

    def test_sandbox_both_tools_and_fixture(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/"case.mir"
            path.write_text("; CHECK: matched\n")
            for name in ("llc", "FileCheck"):
                (path.parent/name).write_bytes(name.encode())
            report = dict(patchedTree=HEADER["llvm"], _sandboxChecks=True)
            row = dict(command=self.cmd, status="UNSUPPORTED")
            with patch.object(compilers, "compiler", return_value=path.parent/"llc") as build, \
                    patch.object(compilers, "sandbox", return_value=["bwrap"]), \
                    patch.object(subprocess, "run", side_effect=[result(), result()]) as proc:
                live_checks.snapshot_test(report, row, path)
            build.assert_called_once_with(HEADER["llvm"], "AArch64", path.parent, assertions=False)
            self.assertEqual(row["regression"], "PASSED")
            for event, name in zip(proc.call_args_list, ["/llc", "/FileCheck"], strict=True):
                args = event.args[0]
                self.assertEqual(args[0], "bwrap")
                self.assertEqual(args[args.index("--")+1], name)
                self.assertIn("/test.mir", args[args.index("--")+2:])

    @real_library_check
    def test_accepted_refutation_separate_from_infrastructure(self):
        fn = dict(status="REFUTED", forward=dict(status="REFUTED", replay="ACCEPTED"),
                  reverse=dict(status="REFUTED", replay="REJECTED"))
        run = dict(file="test.mir", status="TOOL_ERROR", failureKind="TOOLCHAIN",
                   diagnosticFailureKind="FILECHECK_MISMATCH", functions={"f": fn})
        inventory = live_checks.link_reports([dict(pr=1, runs=[run])])
        self.assertEqual(inventory["toolFailures"], {"TOOLCHAIN": 1, "FILECHECK_MISMATCH": 1})
        proof, = inventory["proofRefutations"]
        self.assertEqual((proof["function"], proof["direction"]), ("f", "forward"))


@unittest.skipUnless(os.environ.get("GMIR_PR_TOOLS"), "set GMIR_PR_TOOLS to the trusted pinned manifest")
class PinnedDiagnostics(unittest.TestCase):
    """Exercise the full LLVM fixtures previously probed with a system compiler."""
    cases = {1381, 1418, 1422, 1431, 1426, 1498, 1520, 1663, 1669, 1670, 1675, 1673, 1691, 1692,
             1761, 1762, 1763, 1778, 1822, 1860, 1865, 1873, 1883, 1908, 1912, 1914, 1935}

    def test_original_runs(self):
        from tests import test_pr_diagnostics, test_pr_partial
        revision = HEADER["llvm"]
        tools = json.loads(Path(os.environ["GMIR_PR_TOOLS"]).read_text())
        report = dict(patchedTree=revision, _tools=tools)
        seen, aliases = set(), set()
        with tempfile.TemporaryDirectory() as tmp:
            for module in (test_pr_diagnostics, test_pr_partial):
                for line in module.CASES.strip().splitlines():
                    number, index, relative, _ = line.split(" ", 3)
                    if int(number) not in self.cases:
                        continue
                    with self.subTest(case=number, fixture=relative):
                        path = Path(tmp)/Path(relative).name
                        path.write_bytes(compilers.git("cat-file", "blob", revision + ":llvm/test/CodeGen/" + relative))
                        cmd = module.COMMANDS[int(index)]
                        mir = path.suffix == ".mir"
                        self.assertIn(cmd, gisel.runs(path.read_text(), mir, filecheck=mir))
                        row = dict(command=cmd, status="UNSUPPORTED")
                        live_checks.snapshot_test(report, row, path)
                        self.assertEqual(row.get("regression"), "PASSED", row)
                        self.assertEqual(row["status"], "UNSUPPORTED")
                        self.assertNotIn("passCompatibility", row)
                        self.assertEqual(row["compiler"]["revision"], revision)
                        self.assertEqual(row["fileCheck"]["revision"], revision)
                        # Independent execution of the original, fixed RUN without a shell.
                        args = gisel.llc_tokens(cmd)[1:]
                        stdin = "<" in args
                        drop = ("<", "%s", "2>&1") if stdin else ("2>&1",)
                        raw = [a.replace("%s", str(path)) for a in args if a not in drop]
                        out = subprocess.run([row["compiler"]["path"], *raw], cwd=tmp, timeout=30,
                                             input=path.read_bytes() if stdin else None, stdout=subprocess.PIPE,
                                             stderr=subprocess.STDOUT if "2>&1" in args else subprocess.PIPE)
                        self.assertEqual(out.returncode, 0, out.stderr)
                        self.assertEqual(row["fileCheckInputSHA256"], hashlib.sha256(out.stdout).hexdigest())
                        flags = [a.replace("%s", str(path)) for a in shlex.split(cmd.partition("|")[2])[1:]]
                        check = subprocess.run([row["fileCheck"]["path"], *flags], cwd=tmp, timeout=30,
                                               input=out.stdout, capture_output=True)
                        self.assertEqual(check.returncode, 0, check.stderr)
                        seen.add(int(number))
                        if "reg-bank-select" in cmd:
                            old = dict(command=cmd.replace("reg-bank-select", "regbankselect"), status="UNSUPPORTED")
                            live_checks.snapshot_test(report, old, path)
                            self.assertEqual(old.get("regression"), "PASSED", old)
                            self.assertEqual(old["passCompatibility"]["used"], "reg-bank-select")
                            self.assertEqual(old["fileCheckInputSHA256"], row["fileCheckInputSHA256"])
                            aliases.add(int(number))
        self.assertEqual(seen, self.cases)
        self.assertEqual(aliases, {1670, 1778, 1822, 1865, 1908, 1914, 1935})
