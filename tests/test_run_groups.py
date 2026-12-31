"""The rules of tests/run_groups.py: when is a test group reused, and when does it run?

Most tests make a small project with its own toolchain and tools, and start the runner in it. The project has two fake
test modules, test_fuzz and test_graph, and its copy of the runner has them in REUSABLE.
"""
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import sysconfig
import tempfile
import time
import unittest

import region_fixtures as fx
import run_groups
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

HERE = Path(__file__).resolve().parent
ONE = "import unittest\nclass T(unittest.TestCase):\n    def test_x(self):\n        {}\n"
SKIPS = """import unittest
class T(unittest.TestCase):
    def test_x(self):
        "The first line of a comment."
        self.skipTest("no llc")
    def test_other(self):
        {}
"""
# Run the module argv[1]. Print each file that it opens and each program that it starts.
WATCH = """import os, sys, unittest
def hook(event, args):
    if event == "open" and isinstance(args[0], (str, bytes, os.PathLike)):
        print("READS", os.path.realpath(os.fsdecode(args[0])), file=sys.__stderr__)
    if event in ("subprocess.Popen", "os.system", "os.exec", "os.posix_spawn", "os.spawn", "os.fork", "os.forkpty"):
        print("STARTS", event, args and args[0], file=sys.__stderr__)
sys.addaudithook(hook)
unittest.main(None, argv=["watch", sys.argv[1]])
"""


def setUpModule():
    # Some tests have a stand-in for leanchecker or damaged records, or are about the groups of the library audit.
    # No test may see the library cache.
    fx.real_library_checks()


@real_library_check
class Project(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.top = Path(tmp.name).resolve()
        self.root, self.build = self.top / "project", self.top / "project/.build"
        self.logs, self.records = self.build / "logs", self.build / "records"
        for name, text in {
                "project/docs/page.md": "page\n", "project/integration/code.py": "VALUE = 1\n",
                "project/.lake/build/lib/A.olean": "olean", "project/.git/index": "index",
                "project/tests/One.lean": "-- one\n", "project/tests/test_graph.py": ONE.format("pass"),
                "project/tests/test_fuzz.py": ONE.format("pass"), "project/tests/test_other.py": ONE.format("pass"),
                "toolchain/lib/Init.olean": "init"}.items():
            self.put(name, text)
        self.tool("lean", f'if [ "$1" = --print-prefix ]; then echo {self.top}/toolchain; else cat "$1"; fi')
        self.tool("lake", 'shift; exec "$@"')
        self.tool("llc", "echo 1")
        runner = (HERE / "run_groups.py").read_text()
        self.assertEqual(runner.count("REUSABLE = set()\n"), 1)
        self.put("project/tests/run_groups.py", runner.replace("REUSABLE = set()\n", 'REUSABLE = {"test_fuzz", "test_graph"}\n'))
        self.env = dict(PATH=f"{self.top}/bin:/usr/bin:/bin", LANG="C.UTF-8")
        self.jobs = dict(a="test_graph.T.test_x")

    def put(self, name, text):
        path = self.top / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def tool(self, name, text):
        self.put(f"bin/{name}", f"#!/bin/sh\n{text}\n").chmod(0o755)

    def command(self, *args, reuse=True):
        jobs = self.put("jobs", "".join(f"{k} {v}\n" for k, v in self.jobs.items()))
        records = ["--reuse", "--records", str(self.records)] if reuse else []
        return [sys.executable, "-B", "-S", "tests/run_groups.py", str(jobs), "--logs", str(self.logs), *records, *args]

    def go(self, *args, code=0, **options):
        """Run the groups. Return the result of each group, and keep the output."""
        run = subprocess.run(self.command(*args, **options), cwd=self.root, env=self.env, capture_output=True, text=True)
        self.out = run.stdout + run.stderr
        self.assertEqual(run.returncode, code, self.out)
        return {name: result for result, name in re.findall(r"^(ok|reused|FAIL) +([\w-]+) ", run.stdout, re.M)}


class Reuse(Project):
    def test_an_identical_state_is_reused_and_listed(self):
        self.jobs["b"] = "test_fuzz"
        self.assertEqual(self.go(), dict(a="ok", b="ok"))
        self.assertIn("groups: 2, run: 2, reused: 0, failed: 0", self.out)
        self.assertEqual(self.go(), dict(a="reused", b="reused"))
        self.assertIn("groups: 2, run: 0, reused: 2, failed: 0", self.out)
        rows = re.findall(r"^reused \w key [0-9a-f]{64} passed \d{4}-\d\d-\d\dT\S+ \(\d+ s\) Ran 1 test log (\S+)$",
                          self.out, re.M)
        self.assertEqual(len(rows), 2, self.out)
        for log in rows:
            self.assertIn("Ran 1 test", Path(log).read_text())

    def test_without_the_option_and_in_full_mode_all_groups_run(self):
        self.go()
        self.assertEqual(self.go(reuse=False), dict(a="ok"))
        self.assertEqual(self.go("--full"), dict(a="ok"))
        self.assertIn("full run, no reuse", self.out)
        self.go("--reuse", reuse=False, code=2)

    def test_each_part_of_the_state_is_an_input(self):
        page, olean = self.root / "docs/page.md", self.root / ".lake/build/lib/A.olean"
        changes = dict(
            source=lambda: self.put("project/integration/code.py", "VALUE = 2\n"),
            test=lambda: self.put("project/tests/test_other.py", ONE.format("return")),
            document=lambda: page.write_text("new\n"),
            olean=lambda: olean.write_text("other"),
            same_size_and_time=lambda: (at := olean.stat(), olean.write_text("OTHER"),
                                        os.utime(olean, ns=(at.st_atime_ns, at.st_mtime_ns))),
            new_file=lambda: self.put("project/.build/new.txt", ""),
            bytecode=lambda: self.put("project/integration/__pycache__/code.cpython-313.pyc", ""),
            mode=lambda: page.chmod(0o755),
            link=lambda: (self.root / "docs/link.md").symlink_to(page),
            other_link=lambda: ((self.root / "docs/link.md").unlink(),
                                (self.root / "docs/link.md").symlink_to(self.root / "tests/One.lean")),
            toolchain=lambda: self.put("toolchain/lib/Init.olean", "other"),
            tool=lambda: self.tool("llc", "echo 2"),
            variable=lambda: self.env.update(GMIR_CACHE="/x"),
            source_time=lambda: os.utime(self.root / "integration/code.py", (1, 1)),
            time_limit=lambda: self.limit.extend(["--timeout", "100"]),
            command=lambda: self.jobs.update(a="test_graph"))
        self.limit = []
        self.go()
        for name, change in changes.items():
            with self.subTest(name):
                change()
                self.assertEqual(self.go(*self.limit), dict(a="ok"), self.out)
                self.assertIn("[recorded]", self.out)
                self.assertEqual(self.go(*self.limit), dict(a="reused"))

    def test_the_outputs_and_git_are_not_inputs(self):
        gate = self.put("project/.build/x.gate.log", "")
        self.go("--gate-log", str(gate))
        gate.write_text("more")
        self.put("project/.git/index", "other")
        self.env.update(SHLVL="7", INVOCATION_ID="x")
        self.assertEqual(self.go("--gate-log", str(gate)), dict(a="reused"))
        self.go("--gate-log", str(self.root / "integration/code.py"), code=2)
        # The state has no entry for a gate log. A directory would hide each file in it.
        self.put("project/.build/folder.log/input", "")
        self.go("--gate-log", str(self.root / ".build/folder.log"), code=2)

    def test_a_damaged_record_is_not_reused(self):
        self.go()
        record, = self.records.glob("*.json")
        good = record.read_text()
        for text in ("", "{", "[]", "{}", good.replace('"body"', '"other"'), "[" * 100000):
            with self.subTest(text[:20]):
                record.write_text(text)
                self.assertEqual(self.go(), dict(a="ok"))
                self.assertIn("The record of a is damaged. The group runs.", self.out)
                self.assertEqual(self.go(), dict(a="reused"))

    def test_an_output_directory_with_another_file_is_rejected(self):
        for option, folder in (("--logs", "logs"), ("--records", "records")):
            other = self.put(f"project/.build/{folder}/notes.md", "")
            with self.subTest(option):
                self.go(code=2)
                self.assertIn("notes.md", self.out)
            other.unlink()
            for bad in ("integration/new", ".", ".build", "tests"):
                with self.subTest(option, bad=bad):
                    self.go(option, str(self.root / bad), code=2)
        self.assertFalse((self.root / "integration/new").exists())


@real_library_check
class NoRecord(Project):
    def test_a_failure_a_timeout_and_an_interrupted_group(self):
        flag = self.top / "flag"
        flag.write_text("")
        body = f"import os, time; os.path.exists({str(flag)!r}) and {{}}"
        # The file `flag` is outside the state, so only the first result can prevent the reuse.
        for name, action, limit in (("failure", "self.fail()", 100), ("timeout", "time.sleep(60)", 3)):
            with self.subTest(name):
                self.put("project/tests/test_graph.py", ONE.format(body.format(action)))
                flag.write_text("")
                self.assertEqual(self.go("--timeout", str(limit), code=1), dict(a="FAIL"))
                self.assertIn("failed: 1", self.out)
                flag.unlink()
                self.assertEqual(self.go("--timeout", str(limit)), dict(a="ok"))
        flag.write_text("")
        started = self.top / "started"
        self.put("project/tests/test_graph.py", ONE.format(
            body.format(f"(open({str(started)!r}, 'w').close(), time.sleep(60))")))
        process = subprocess.Popen(self.command(), cwd=self.root, env=self.env, stdout=subprocess.PIPE, text=True)
        while not started.exists() and process.poll() is None:
            time.sleep(.05)
        process.send_signal(signal.SIGTERM)
        self.assertIn("interrupted", process.communicate(timeout=30)[0])
        self.assertEqual(process.returncode, 130)
        flag.unlink()
        self.assertEqual(self.go(), dict(a="ok"))

    def test_a_later_pass_keeps_the_earlier_log(self):
        self.put("project/tests/test_graph.py", ONE.format("import sys, time; print(time.time_ns(), file=sys.stderr)"))
        self.go()
        first, = self.records.glob("*.log")
        text = first.read_text()
        self.go("--full")
        self.assertEqual(len(list(self.records.glob("*.log"))), 2)
        self.assertEqual(first.read_text(), text)

    def test_a_later_failure_in_the_same_state_removes_the_record(self):
        flag = self.top / "flag"
        self.put("project/tests/test_graph.py", ONE.format(f"import os; self.assertFalse(os.path.exists({str(flag)!r}))"))
        self.go()
        flag.write_text("")
        self.assertEqual(self.go("--full", code=1), dict(a="FAIL"))
        self.assertEqual(self.go(code=1), dict(a="FAIL"))

    def test_an_unexpected_skip(self):
        runner = self.root / "tests/run_groups.py"
        runner.write_text(runner.read_text().replace("EXPECTED_SKIPS = set()", "EXPECTED_SKIPS = {'test_graph.T.test_x'}"))
        self.jobs = dict(a="test_graph")
        self.put("project/tests/test_graph.py", SKIPS.format("self.skipTest('x')"))
        self.go()
        self.assertIn("unexpected skip of test_graph.T.test_other]", self.out)
        self.assertEqual(self.go(), dict(a="ok"))
        self.put("project/tests/test_graph.py", SKIPS.format("pass"))
        self.go()
        self.assertIn("[recorded]", self.out)
        self.assertEqual(self.go(), dict(a="reused"))

    def test_a_change_during_the_run(self):
        self.put("project/tests/test_graph.py", ONE.format("open('docs/page.md', 'a').write('x')"))
        for _ in range(2):
            self.assertEqual(self.go(), dict(a="ok"))
            self.assertRegex(self.out, r"not recorded: the state changed: \S+/docs/page\.md\]")

    def test_an_entry_that_nobody_can_read(self):
        self.go()
        (self.root / "docs/broken").symlink_to("absent")
        for _ in range(2):
            self.assertEqual(self.go(), dict(a="ok"))
            self.assertIn("It reuses and records nothing", self.out)

    def test_bytecode_outside_the_checkout_is_not_read(self):
        """PYTHONPYCACHEPREFIX names a directory outside the state. Its old bytecode of a test must not run."""
        self.env["PYTHONPYCACHEPREFIX"] = str(self.top / "pycache")
        source = self.root / "tests/test_graph.py"
        subprocess.run([sys.executable, "-c", f"import py_compile; py_compile.compile({str(source)!r}, doraise=True)"],
                       env=self.env, check=True)
        self.assertTrue(list((self.top / "pycache").rglob("test_graph*.pyc")))
        # An edit with the same size and time: Python accepts the old bytecode if it reads it.
        at = source.stat()
        source.write_text(ONE.format("1//0"))
        os.utime(source, ns=(at.st_atime_ns, at.st_mtime_ns))
        self.assertEqual(self.go(code=1), dict(a="FAIL"))
        self.assertIn("ZeroDivisionError", (self.logs / "a.log").read_text())
        self.assertEqual(self.go(code=1), dict(a="FAIL"))

    def test_a_damaged_record(self):
        for end, change in ((".json", lambda b: b[:-20]), (".json", lambda b: b.replace(b'"seconds": ', b'"seconds": 1')),
                            (".log", lambda b: b + b"x"), (".log", None)):
            self.go("--full")
            path, = self.records.glob("*.json")
            if end == ".log":
                path = self.records / f"a.{json.loads(path.read_text())['body']['log']}.log"
            path.write_bytes(change(path.read_bytes())) if change else path.unlink()
            self.assertEqual(self.go(), dict(a="ok"))
            self.assertIn("The record of a is damaged", self.out)
            self.assertEqual(self.go(), dict(a="reused"))
        record, = self.records.glob("*.json")
        self.assertEqual(sorted(json.loads(record.read_text())), ["body", "sha256"])
        self.assertFalse(list(self.records.glob(".new-*")))


@real_library_check
class Always(Project):
    def test_a_group_that_is_not_in_the_list_always_runs(self):
        self.tool("leanchecker", 'echo "$@"')
        self.jobs = {"a": "test_graph", "other": "test_other", "mixed": "test_graph.T test_other.T",
                     "lean": "tests/One.lean", "leanchecker": "Main GMIR.A"}
        for a in ("ok", "reused"):
            self.assertEqual(self.go(), dict(a=a, other="ok", mixed="ok", lean="ok", leanchecker="ok"))
            self.assertEqual(self.out.count("[not recorded: always runs]"), 4)
        self.assertEqual((self.logs / "leanchecker.log").read_text(), "Main GMIR.A\n")
        self.put("project/tests/One.lean", "'x' depends on axioms: [sorryAx]\n")
        self.assertEqual(self.go(code=1)["lean"], "FAIL")

    def test_a_change_of_the_llvm_tools_in_the_home_directory(self):
        """These tools are not in the state, so the modules that use them always run."""
        tool = self.put("home/.cache/lean-gmir/ir-tools/bin/llvm-as", "")
        self.jobs = dict(a="test_region_alignment")
        self.put("project/tests/test_region_alignment.py", ONE.format(f"open({str(tool)!r}).close()"))
        self.assertEqual(self.go(), dict(a="ok"))
        tool.unlink()
        self.assertEqual(self.go(code=1), dict(a="FAIL"))

    def test_the_listed_modules_read_no_file_outside_the_state(self):
        """Run the real modules. They must pass, open only files in the state and start no program.

        A started program can read files that this hook does not see. For example, leanchecker reads each directory
        in LEAN_PATH, and an inherited LEAN_PATH can name a directory outside the state.
        """
        env = {k: v for k, v in os.environ.items() if k not in run_groups.DROPPED}
        env.update(PYTHONPATH="tests:region-core/tests", PYTHONDONTWRITEBYTECODE="1")
        lean = subprocess.run(["lean", "--print-prefix"], cwd=HERE.parent, capture_output=True, text=True, check=True)
        known = tuple(os.path.realpath(x) + "/" for x in (
            HERE.parent, lean.stdout.strip(), sysconfig.get_path("stdlib"), tempfile.gettempdir(), "/dev", "/proc"))
        for module in sorted(run_groups.REUSABLE):
            with self.subTest(module):
                run = subprocess.run([sys.executable, "-B", "-S", "-c", WATCH, module], cwd=HERE.parent, env=env,
                                     capture_output=True, text=True)
                self.assertEqual(run.returncode, 0, run.stderr[-2000:])
                self.assertRegex(run.stderr, r"(?m)^Ran [1-9]\d* tests? in [^\n]*\n\nOK\s*\Z")
                self.assertEqual(re.findall(r"STARTS .+", run.stderr), [])
                reads = set(re.findall(r"READS (.+)", run.stderr))
                self.assertTrue(reads)
                self.assertEqual({x for x in reads if not x.startswith(known)}, set())

    def test_the_watch_sees_a_started_program(self):
        """The check of the listed modules sees a program that a module starts, also through a helper module."""
        self.put("project/tests/helper.py", "import subprocess\ndef check():\n    subprocess.run(['true'])\n")
        self.put("project/tests/test_starts.py", ONE.format("import helper; helper.check()"))
        run = subprocess.run([sys.executable, "-B", "-S", "-c", WATCH, "test_starts"], cwd=self.root,
                             env=dict(self.env, PYTHONPATH="tests"), capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertRegex(run.stderr, r"(?m)^STARTS subprocess\.Popen true$")

    def test_the_list_has_no_test_of_replay_tampering_or_the_audit(self):
        about = re.compile(r"strict\(|--strict\b|test_\w*(replay|strict|refuse)|tamper|forge|corrupt|audit|\baxioms\b"
                           r"|leanchecker|mutant|mock\.patch|\bevidence\b|eventRefs|\bbind\(|check_binding\(|BindingError", re.I)
        texts = {p.stem: p.read_text() for d in ("tests", "region-core/tests") for p in (HERE.parent / d).glob("test_*.py")}
        for module in run_groups.REUSABLE:
            with self.subTest(module):
                self.assertNotRegex(texts[module], about)
        # The expression finds the modules in the job list of stage C1 that are about these subjects.
        for module in ("test_region_replay", "test_region_compose", "test_refinement", "test_region_incremental",
                       "test_region_chunks", "test_region_loop_mutants", "test_region_lean_binding",
                       "test_region_isolated_core", "test_region_choice", "test_shifts", "test_divisions", "test_flags",
                       "test_control", "test_regions", "test_region_baseline", "test_pipeline", "test_cli"):
            with self.subTest(module):
                self.assertRegex(texts[module], about)
        # One test alone is sufficient: a changed plan that the checker must reject, in a module without other signs.
        hardening = texts["test_hardening"].split("    def test_checker_alone(self):\n")[1].split("\nclass ")[0]
        self.assertRegex("    def test_checker_alone(self):\n" + hardening, about)
        # One test of test_region_loop_mutants has only this sign.
        self.assertRegex('self.assertEqual(row["function"]["axioms"], AXIOMS)', about)


if __name__ == "__main__":
    unittest.main()
