"""Diagnostic replay and IR selection on distinct upstream LLVM RUNs."""
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tests.test_pr_infra import gisel, live_ir, live_pr, test_live_pr
import compilers
import live_checks
from worker import HEADER
if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


def records(name):
    with Path(__file__).with_name(name).open() as stream:
        yield from csv.reader(stream, delimiter="\t", quoting=csv.QUOTE_NONE)


REPLAYS = list(records("pr_replay_profiles.tsv"))
PREFIXES = list(records("pr_ir_prefixes.tsv"))


def module(triple, mir):
    if not triple:
        return ""
    field = f'target triple = "{triple}"\n'
    return "--- |\n  " + field + "...\n" if mir else field


def change_run(name, src, item):
    def files(number, report):
        report.update(patchedTree="head", passHints=[])
        return [dict(item, filename=name)]

    def compare(row, path, flags, cut, names, binaries, report):
        row["selected"] = set(names)

    with tempfile.TemporaryDirectory() as d, patch.object(gisel, "pr_files", files), \
            patch.object(live_pr, "apply_patch", side_effect=lambda r, items, path: items), \
            patch.object(live_pr, "git", return_value=src.encode()), \
            patch.object(live_ir, "builds", return_value={}), patch.object(live_ir, "compare", compare):
        report = live_pr.inspect("1", Path(d), None, "main", tools={})
    return {row.get("command"): row for row in report["runs"]}


def prefix_edit(relative, src, line):
    new = src.split("\n")[line-1]
    item = dict(status="modified", additions=1, deletions=1,
                patch=f"@@ -{line} +{line} @@\n-{new} old\n+{new}")
    return change_run("llvm/test/CodeGen/" + relative, src, item)


def analyze_command(report, path, src, command):
    with patch.object(gisel, "runs", return_value=[command]):
        if path.suffix == ".mir":
            item = dict(filename=path.name, status="added")
            row, = live_pr.analyze(item, src, None, {}, report=report, path=path)
        else:
            with patch.object(live_ir, "builds", side_effect=ValueError("missing baseline")):
                live_ir.analyze(report, path.name, path, src, None)
            row, = report["runs"]
    return row


class ReplayProfiles(unittest.TestCase):
    def route(self, relative, triple, cmd):
        target = relative.split("/")[0]
        mir = relative.endswith(".mir")
        src = ("#" if mir else ";") + " RUN: " + cmd + "\n" + module(triple, mir)
        if mir:
            prefixes = live_pr.filecheck_prefixes(cmd).split(",")
            src += ("---\nname: f\nbody: |\n  bb.0:\n"
                    f"    ; {prefixes[0]}-LABEL: name: f\n"
                    + "".join(f"    ; {p}: COPY\n" for p in prefixes)
                    + "    %0:_(s32) = G_CONSTANT i32 7\n...\n")
        else:
            src += "define void @f() { ret void }\n"
        report = dict(main="base", patchedTree="head", passHints=[], runs=[],
                      _tools={"head": {target: {}, "FileCheck": {}}})
        ok = subprocess.CompletedProcess([], 0, b"snapshot", b"")
        with tempfile.TemporaryDirectory() as d, \
                patch.object(live_ir, "trusted_tool", side_effect=lambda r, rev, t: dict(path=t)), \
                patch.object(subprocess, "run", return_value=ok) as proc:
            path = Path(d)/Path(relative).name
            path.write_text(src)
            row = analyze_command(report, path, src, cmd)
            self.assertEqual(row.get("regression"), "PASSED", (relative, cmd, row.get("reason")))
            if mir:
                self.assertEqual(row.get("status") or row["functions"]["f"]["status"], "UNSUPPORTED")
            else:
                self.assertEqual((row["status"], row["stage"], row["failureKind"]),
                                 ("TOOL_ERROR", "build", "TOOLCHAIN"))
                self.assertEqual(row["reason"], "missing baseline")
            llc, checker = proc.call_args_list
            tokens = gisel.llc_tokens(cmd)[1:]
            args = [a for a in tokens if a not in ("<", "%s", "-o", "-")]
            self.assertEqual(llc.args[0], [target, *args, "-" if "<" in tokens else str(path), "-o", "-"])
            self.assertEqual(llc.kwargs["input"], src.encode() if "<" in tokens else None)
            checks = shlex.split(cmd.partition("|")[2])[1:]
            self.assertEqual(checker.args[0], ["FileCheck", str(path), *(a for a in checks if a != "%s")])
            self.assertEqual(checker.kwargs["input"], b"snapshot")


class IRPrefixes(unittest.TestCase):
    def route(self, relative, gi, name, line, triple, active, sibling, check):
        src = (f"; RUN: {active}\n; RUN: {sibling}\n" + module(triple, False)
               + f"define void @{name}() {{\n{check}\n  ret void\n}}\n")
        rows = prefix_edit(relative, src, 4 + bool(triple))
        self.assertIn("unaffected", rows[sibling], relative)
        self.assertNotIn("selected", rows[sibling])
        if gi == "1":
            self.assertEqual(rows[active]["selected"], {name})
        else:
            self.assertNotIn(active, rows)


def case(args):
    def run(self):
        self.route(*args)
    return run


for suite, cases in ((ReplayProfiles, REPLAYS), (IRPrefixes, PREFIXES)):
    for number, *fields in cases:
        label = re.sub(r"\W", "_", fields[0])
        setattr(suite, f"test_p{number}_{label}", case(fields))
del suite


class Inventory(unittest.TestCase):
    def test_independent_inputs(self):
        rows = REPLAYS + PREFIXES
        self.assertEqual([int(r[0]) for r in rows], list(range(2101, 2601)))
        self.assertEqual(len({r[1] for r in rows}), len(rows))
        self.assertEqual(len({r[3] for r in REPLAYS}), len(REPLAYS))
        groups = {(live_pr.filecheck_prefixes(r[6]), live_pr.filecheck_prefixes(r[7])) for r in PREFIXES}
        self.assertEqual(len(groups), len(PREFIXES))
        profiles = set()
        for _, relative, triple, cmd in REPLAYS:
            target = relative.split("/")[0]
            tokens = gisel.llc_tokens(cmd)[1:]
            stages, controls = [], []
            for i, token in enumerate(tokens):
                key, _, value = token.lstrip("-").partition("=")
                if key in ("passes", "run-pass", "stop-before", "stop-after"):
                    stages.append((key, value or tokens[i+1]))
                elif token.startswith("-") and key not in ("o", "", "mtriple", "mattr", "mcpu", "simplify-mir", "x"):
                    controls.append(key)
            profiles.add((target, tuple(stages), tuple(sorted(controls))))
        self.assertEqual(len(profiles), len(REPLAYS))


@unittest.skipUnless(os.environ.get("GMIR_PR_TOOLS"), "provide LLVM tools for pinned fixture checks")
class PinnedProfiles(unittest.TestCase):
    @real_library_check
    def test_replay(self):
        rev = HEADER["llvm"]
        manifest = json.loads(Path(os.environ["GMIR_PR_TOOLS"]).read_text())
        report = dict(patchedTree=rev, _tools=manifest)
        # Validate each binary once for this batch of immutable inputs.
        tools = {target: live_ir.trusted_tool(report, rev, target)
                 for target in {r[1].split("/")[0] for r in REPLAYS} | {"FileCheck"}}

        def trusted(report, revision, key):
            self.assertEqual(revision, rev)
            return tools[key]

        with tempfile.TemporaryDirectory() as d, patch.object(live_ir, "trusted_tool", trusted):
            for number, relative, triple, cmd in REPLAYS:
                with self.subTest(case=number, file=relative):
                    name = "llvm/test/CodeGen/" + relative
                    path = Path(d)/Path(relative).name
                    path.write_bytes(compilers.git("cat-file", "blob", rev + ":" + name))
                    src = path.read_text()
                    mir = name.endswith(".mir")
                    self.assertIn(cmd, gisel.runs(src, mir=mir, filecheck=mir))
                    if triple:
                        self.assertEqual(gisel.target_fields(src, indicators=mir)["triple"], triple)
                    old = analyze_command(dict(main="base", patchedTree=rev, runs=[], passHints=[], _tools={}),
                                          path, src, cmd)
                    row = analyze_command(dict(report, main="base", runs=[], passHints=[]), path, src, cmd)
                    self.assertEqual(row.get("regression"), "PASSED", row.get("reason"))
                    for key in ("status", "stage", "reason", "failureKind", "functions"):
                        self.assertEqual(row.get(key), old.get(key))
                    self.assertNotIn("passCompatibility", row)
                    self.assertEqual(row["fileCheckExit"], 0)
                    # Run the upstream argv independently, including the original
                    # input mode and output defaults. No lit shell execution.
                    args = gisel.llc_tokens(cmd)[1:]
                    data = None
                    if "<" in args:
                        pos = args.index("<")
                        self.assertEqual(args[pos+1], "%s")
                        del args[pos:pos+2]
                        data = path.read_bytes()
                    out = subprocess.run([row["compiler"]["path"], *(a.replace("%s", str(path)) for a in args)],
                                         input=data, capture_output=True, timeout=15, cwd=d)
                    self.assertEqual(out.returncode, 0, out.stderr)
                    self.assertEqual(row["fileCheckInputSHA256"], hashlib.sha256(out.stdout).hexdigest())

    def test_prefixes(self):
        for number, relative, gi, name, line, triple, active, sibling, check in PREFIXES:
            with self.subTest(case=number, file=relative):
                src = compilers.git("cat-file", "blob", HEADER["llvm"] + ":llvm/test/CodeGen/" + relative).decode()
                self.assertIn(sibling, gisel.runs(src))
                self.assertEqual(src.split("\n")[int(line)-1].strip().replace("\t", " "), check)
                rows = prefix_edit(relative, src, int(line))
                self.assertIn("unaffected", rows[sibling])
                if gi == "1":
                    self.assertEqual(rows[active]["selected"], {name})
                else:
                    self.assertNotIn(active, rows)


class SelectionBoundaries(unittest.TestCase):
    a = "llc -mtriple=aarch64 -global-isel %s -o - | FileCheck %s --check-prefixes=A,SHARED"
    b = a.replace("=A,", "=B,")
    header = f"; RUN: {a}\n; RUN: {b}\n"
    body = ("define i32 @f() {\n; A: old\n; B: right\n; SHARED: common\n  ret i32 1\n}\n"
            "define void @g() {\n; B: second\n  ret void\n}\n")

    def rows(self, old, new):
        return change_run("llvm/test/CodeGen/AArch64/x.ll", new, test_live_pr.Frontend.change(old, new))

    def test_mixed_edits(self):
        old = self.header + self.body
        new = old.replace("old", "new").replace("second", "changed")
        rows = self.rows(old, new)
        self.assertEqual(rows[self.a]["selected"], {"f"})
        self.assertEqual(rows[self.b]["selected"], {"g"})
        rows = self.rows(old, new.replace("ret i32 1", "ret i32 2"))
        self.assertEqual(rows[self.b]["selected"], {"f", "g"})

    def test_check_addition_and_deletion(self):
        old = self.header + self.body
        for line in ("; A: old\n", "; SHARED: common\n"):
            new = old.replace(line, "")
            for before, after in ((old, new), (new, old)):
                rows = self.rows(before, after)
                self.assertEqual(rows[self.a]["selected"], {"f"})
                if "SHARED" in line:
                    self.assertEqual(rows[self.b]["selected"], {"f"})
                else:
                    self.assertIn("unaffected", rows[self.b])

    def test_moved_directive(self):
        old = self.header + self.body
        rows = self.rows(old, old.replace("A: old", "B: other"))
        for cmd in (self.a, self.b):
            self.assertEqual(rows[cmd]["selected"], {"f"})

    def test_leading_and_trailing_checks(self):
        for old in (self.header + "; A-LABEL: f:\n; SHARED: txt\n" + self.body,
                    self.header + self.body + "; A-LABEL: f:\n; SHARED: txt\n"):
            rows = self.rows(old, old.replace("txt", "other"))
            self.assertEqual(rows[self.a]["selected"], {"f"})
            self.assertIn("unaffected", rows[self.b])

    def test_changed_attributes_still_reach_sibling(self):
        old = self.header + self.body.replace("@f()", "@f() #0") + "attributes #0 = { nounwind }\n"
        rows = self.rows(old, old.replace("old", "new").replace("nounwind", "readonly"))
        self.assertEqual(rows[self.b]["selected"], {"f"})

    def test_literal_inside_function(self):
        old = self.header + self.body.replace("ret void", 'call void asm sideeffect "nop\n; A: text\n", ""()\n ret void')
        rows = self.rows(old, old.replace("text", "data"))
        self.assertEqual(rows[self.b]["selected"], {"g"})

    def test_fresh_command_gets_whole_module(self):
        old = self.header + self.body
        new = old.replace("old", "new").replace(self.b, self.b + " --allow-empty")
        rows = self.rows(old, new)
        self.assertEqual(rows[self.b + " --allow-empty"]["selected"], {"f", "g"})

    def test_unknown_checks_and_inline_code(self):
        old = self.header + self.body
        for new in (old.replace("old", "other").replace("A: other", "C: other"),
                    old.replace("ret i32 1", "ret i32 2 ; A: x")):
            rows = self.rows(old, new)
            self.assertEqual(rows[self.b]["selected"], {"f"})

    def test_no_filecheck_keeps_conservative_selection(self):
        bare = self.b.partition("|")[0].strip()
        old = (self.header + self.body).replace(self.b, bare)
        rows = self.rows(old, old.replace("old", "new"))
        self.assertEqual(rows[bare]["selected"], {"f"})


class ReplayBoundaries(unittest.TestCase):
    cmd = "llc -mtriple=aarch64 -global-isel -stop-after=ir-translator < %s | FileCheck %s"

    def test_no_free_form_pass_chains(self):
        stage = "post-ra-pseudos,si-shrink-instructions"
        cmd = f"llc -mtriple=amdgpu9.00 -run-pass={stage} %s -o -"
        live_checks.snapshot_flags(gisel.llc_tokens(cmd), True)
        for bad in (cmd.replace(stage, "si-shrink-instructions,post-ra-pseudos"),
                    cmd.replace(stage, stage + ",machine-cse"), cmd.replace("amdgpu9.00", "x86_64"),
                    cmd.replace(stage, "'post-ra-pseudos,si-shrink-instructions O0'"),
                    cmd + " -x=ir", cmd + " -verify-coalescing", cmd + " -passes=machine-cse",
                    cmd + " 2>&1", cmd + " -o -", cmd + " -load=other", cmd.replace("-o -", "-o %t")):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                live_checks.snapshot_flags(gisel.llc_tokens(bad), True)

    def test_early_capture_scope(self):
        cmd = self.cmd.partition("|")[0]
        for bad in (cmd + " -filetype=obj", cmd + " -o %t", cmd + " -stop-before=legalizer",
                    cmd + " -amdgpu-enable-vopd=0", cmd + " -O1 -O2", cmd + " -load=other",
                    cmd + " 2>&1", cmd.replace("-global-isel", "-global-isel=0"),
                    cmd.replace("ir-translator", "riscv-prelegalizer-combiner"),
                    cmd.replace("ir-translator", "unknown"), cmd.replace("< ", "")):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                live_checks.snapshot_flags(gisel.llc_tokens(bad), False)

    def test_patched_only_and_paired(self):
        for cmd in (self.cmd, self.cmd.replace("-stop-after=ir-translator ", "")):
            report = dict(runs=[], patchedTree="head", passHints=[], _tools={})
            text = "; RUN: " + cmd + "\ndefine void @f() { ret void }\n"
            with patch.object(live_ir, "builds", return_value={}) as build, \
                    patch.object(live_ir, "compare") as compare, patch.object(live_checks, "snapshot_test") as check:
                live_ir.analyze(report, "f.ll", Path("f.ll"), text, None)
                check.assert_called_once()
                build.assert_not_called()
                self.assertEqual(report["runs"][0]["status"], "UNSUPPORTED")
                report.update(main="base")
                live_ir.analyze(report, "f.ll", Path("f.ll"), text, None)
                build.assert_called_once()
                self.assertTrue(compare.called)
                check.assert_called_once()

    def test_missing_revision(self):
        with self.assertRaisesRegex(ValueError, "missing compiler revision"):
            live_ir.builds({}, "X86", Path("."))

    @real_library_check
    def test_failed_replay_preserves_baseline_failure(self):
        report = dict(main="base", patchedTree="head", _tools={"head": {"AArch64": {}, "FileCheck": {}}},
                      runs=[], passHints=[])
        ok = subprocess.CompletedProcess([], 0, b"output", b"")
        bad = subprocess.CompletedProcess([], 1, b"", b"did not match")
        with tempfile.TemporaryDirectory() as d, \
                patch.object(live_ir, "trusted_tool", side_effect=lambda r, rev, t: dict(path=t)), \
                patch.object(subprocess, "run", side_effect=[ok, bad]):
            path = Path(d)/"f.ll"
            src = "define void @f() { ret void }\n"
            path.write_text(src)
            row = analyze_command(report, path, src, self.cmd)
        self.assertIn("missing baseline", row["reason"])
        self.assertEqual((row["status"], row["stage"], row["failureKind"]), ("TOOL_ERROR", "build", "TOOLCHAIN"))
        self.assertEqual(row["diagnosticFailureKind"], "FILECHECK_MISMATCH")
