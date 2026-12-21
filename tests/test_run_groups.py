"""The rules of tests/run_groups.py: when is a test group reused, and when does it run?

Each test makes a small project with its own home, toolchain and tools, and starts the real runner in it.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import textwrap
import time
import unittest

import run_groups

HERE = Path(__file__).resolve().parent
TEST = """
import unittest
{head}

class T(unittest.TestCase):
    def test_x(self):
        {body}
"""


class Project(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.top = Path(tmp.name).resolve()
        self.root, self.bin, self.home = self.top / "project", self.top / "bin", self.top / "home"
        self.records, self.logs = self.root / ".build/phase9/records", self.root / ".build/phase9/logs"
        for name, text in {
                "project/.gitignore": ".build/\n.lake/\n__pycache__/\n", "project/README.md": "readme\n",
                "project/docs/page.md": "page\n", "project/integration/code.py": "VALUE = 1\n",
                "project/lakefile.toml": "", "project/lean-toolchain": "fake\n", "project/GMIR/A.lean": "-- a\n",
                "project/.lake/build/lib/lean/GMIR/A.olean": "olean", "project/.lake/build/bin/gmir": "exe",
                "project/tests/RegionOne.lean": "import GMIR.A\n", "project/.build/data.json": "{}",
                "home/.gitconfig": "", "toolchain/lib/Init.olean": "init", "lib/libLLVM.so": "llvm"}.items():
            self.put(name, text)
        self.tool("lean", f'if [ "$1" = --print-prefix ]; then echo {self.top}/toolchain; else cat "$1"; fi')
        self.tool("lake", 'shift; exec "$@"')
        self.tool("leanchecker", "true")
        self.tool("llc", "echo llc 1")
        self.unreviewed = set()
        self.env = dict(PATH=f"{self.bin}:/usr/bin:/bin", HOME=str(self.home), LANG="C.UTF-8")
        self.module("region_a", "import sys; sys.path.insert(0, 'integration'); import code_user")
        self.put("project/integration/code_user.py", "")
        self.module("region_b")
        shutil.copy(HERE / "run_groups.py", self.root / "tests/run_groups.py")
        self.review()
        self.git("init", "-q")
        self.git("add", ".")
        self.git("commit", "-q", "-m", "first")
        self.jobs = {"a": "test_region_a.T.test_x", "b": "test_region_b.T.test_x"}

    def put(self, name, text):
        path = self.top / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def tool(self, name, text):
        self.put(f"bin/{name}", f"#!/bin/sh\n{text}\n").chmod(0o755)

    def module(self, name, head="", body="pass", reviewed=True):
        body = textwrap.indent(textwrap.dedent(body), " " * 8).strip()
        path = self.put(f"project/tests/test_{name}.py", TEST.format(head=head, body=body))
        (self.unreviewed.discard if reviewed else self.unreviewed.add)(path)
        self.review()
        return path

    def review(self):
        """Mark the present test sources as reviewed, without the ones in `unreviewed`."""
        rows = [f"{hashlib.sha256(p.read_bytes()).hexdigest()} tests/{p.name}"
                + (" reuse" if p.name.startswith("test_") else "")
                for p in sorted((self.root / "tests").glob("*.py")) if p not in self.unreviewed]
        self.put("project/tests/run_groups.reviewed", "\n".join(rows) + "\n")

    def git(self, *args):
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@localhost", *args], cwd=self.root, env=self.env,
                       check=True, capture_output=True)

    def command(self, *args, reuse=True, jobs=1):
        listing = self.put("jobs", "".join(f"{k} {v}\n" for k, v in self.jobs.items()))
        records = ["--reuse", "--records", str(self.records)] if reuse else []
        return [sys.executable, "-B", "-S", "tests/run_groups.py", str(listing), "--logs", str(self.logs), "--jobs",
                str(jobs), *records, *args]

    def go(self, *args, code=0, **options):
        """Run the groups. Return the state of each group, and keep the output."""
        run = subprocess.run(self.command(*args, **options), cwd=self.root, env=self.env, capture_output=True,
                             text=True)
        self.out = run.stdout
        self.assertEqual(run.returncode, code, run.stdout + run.stderr)
        rows = re.findall(r"^(ok|reused|FAIL) +([\w-]+) ", run.stdout, re.M)
        self.assertEqual(len(rows), len(self.jobs), run.stdout)
        return {name: state for state, name in rows}

    def saved(self):
        return sorted({p.name.split(".")[0] for p in self.records.glob("*.json")})


class Reuse(Project):
    def test_an_identical_run_is_reused_and_listed(self):
        self.assertEqual(self.go(), dict(a="ok", b="ok"))
        self.assertIn("groups: 2, run: 2, reused: 0, failed: 0", self.out)
        for log in self.logs.glob("*"):
            log.unlink()
        self.assertEqual(self.go(), dict(a="reused", b="reused"))
        self.assertIn("groups: 2, run: 0, reused: 2, failed: 0", self.out)
        for line in [x for x in self.out.splitlines() if x.startswith("reused")]:
            found = re.fullmatch(r"reused (\w) key ([0-9a-f]{64}) passed (\d{4}-\d\d-\d\dT\S+) \(\d+ s\) Ran 1 test "
                                 r"log (\S+)", line)
            self.assertTrue(found, line)
            self.assertIn("Ran 1 test", Path(found[4]).read_text())
        self.assertFalse(list(self.logs.glob("*")))

    def test_reuse_is_off_by_default(self):
        self.go()
        self.assertEqual(self.go(reuse=False), dict(a="ok", b="ok"))
        self.assertIn("no reuse", self.out)
        for extra in (["--reuse"], ["--records", str(self.records)]):
            run = subprocess.run(self.command(*extra, reuse=False), cwd=self.root, env=self.env, capture_output=True)
            self.assertEqual(run.returncode, 2)

    def test_the_output_is_in_a_scratch_directory_or_outside(self):
        good = self.records
        places = [self.root, self.root / "tests", self.root / "new", self.root / ".git", self.root / ".build",
                  self.root / ".build/other", self.root / ".lake", self.root / ".lake/build", self.top]
        for logs, records in [(self.logs, p) for p in (*places, self.logs)] + [(p, good) for p in places]:
            with self.subTest(logs=logs, records=records):
                command = self.command("--logs", str(logs), "--records", str(records))
                run = subprocess.run(command, cwd=self.root, env=self.env, capture_output=True, text=True)
                self.assertEqual(run.returncode, 2, run.stdout + run.stderr)
        self.assertFalse((self.root / "new").exists())
        self.records = self.top / "records"
        self.go()
        self.assertEqual(self.go(), dict(a="reused", b="reused"))

    def test_full_mode_ignores_the_records(self):
        self.go()
        before = {p: p.read_bytes() for p in self.records.iterdir()}
        self.assertEqual(self.go("--full"), dict(a="ok", b="ok"))
        self.assertIn("full run, no reuse", self.out)
        self.assertEqual(before, {p: p.read_bytes() for p in self.records.iterdir()})
        shutil.rmtree(self.records)
        self.go("--full")
        self.assertEqual(self.saved(), [])

    def test_a_new_failure_in_full_mode_forgets_the_pass(self):
        marker = self.top / "marker"
        self.module("region_b", body=f"import os; self.assertFalse(os.path.exists({str(marker)!r}))")
        self.go()
        marker.write_text("")
        self.assertEqual(self.go("--full", code=1), dict(a="ok", b="FAIL"))
        self.assertEqual(self.saved(), ["a"])

    def test_a_failure_removes_only_records(self):
        self.records = self.root / ".build/phase9"
        self.logs = self.top / "logs"
        others = [self.put(f"project/.build/phase9/{x}", "x") for x in ("a.files", "a.gate.log", "a.json", "a.1.json")]
        self.go()
        self.module("region_a", body="self.fail()")
        self.go(code=1)
        self.assertEqual([p.exists() for p in others], [True] * 4)
        self.assertFalse([p for p in self.records.glob("a.*") if p not in others])


class Changes(Project):
    def check(self, change, states, reason=None):
        self.go()
        self.assertEqual(set(self.go().values()), {"reused"})
        change()
        self.assertEqual(self.go(), states, self.out)
        if reason:
            self.assertIn(f"changed: {reason}", self.out)
        self.assertEqual(set(self.go().values()), {"reused"})

    def both(self, name, text="changed", reason=None):
        self.check(lambda: self.put(name, text), dict(a="ok", b="ok"),
                   reason or name.removeprefix("project/"))

    def test_source(self):
        self.both("project/integration/code.py", "VALUE = 2\n")

    def test_a_new_untracked_source(self):
        self.both("project/integration/extra.py", "")

    def test_olean(self):
        self.both("project/.lake/build/lib/lean/GMIR/A.olean")

    def test_built_executable(self):
        self.both("project/.lake/build/bin/gmir")

    def test_mode_of_a_built_executable(self):
        # The directory is not in PATH.
        program = self.root / ".lake/build/bin/gmir"
        program.chmod(0o700)
        self.module("region_a", body="import subprocess; subprocess.run(['true'], check=True)")
        self.check(lambda: program.chmod(0o600), dict(a="ok", b="ok"), ".lake/build/bin/gmir")

    def test_a_program_that_is_not_executable_now_fails(self):
        program = self.put("project/.lake/build/bin/gmir", "#!/bin/sh\n")
        program.chmod(0o700)
        self.module("region_a", body="import subprocess; subprocess.run(['.lake/build/bin/gmir'], check=True)")
        self.go()
        program.chmod(0o600)
        self.assertEqual(self.go(code=1), dict(a="FAIL", b="ok"))

    def test_mode_of_a_document_and_a_tool(self):
        self.check(lambda: (self.root / "docs/page.md").chmod(0o640), dict(a="ok", b="ok"), "names of files")
        self.check(lambda: (self.bin / "llc").chmod(0o700), dict(a="ok", b="ok"), "toolchain, Python or tools")

    def test_target_of_a_link(self):
        self.put("project/integration/other.py", "VALUE = 1\n")
        link = self.root / "integration/link.py"
        link.symlink_to("code.py")

        def change():
            link.unlink()
            link.symlink_to("other.py")
        self.check(change, dict(a="ok", b="ok"), "integration/link.py")

    def test_an_empty_directory(self):
        self.check(lambda: (self.root / "integration/new").mkdir(), dict(a="ok", b="ok"), "names of files")

    def test_a_reference_and_a_setting_of_the_repository(self):
        self.check(lambda: self.git("tag", "x"), dict(a="ok", b="ok"), "commit")
        self.check(lambda: self.git("config", "x.y", "z"), dict(a="ok", b="ok"), "commit")

    def test_data_in_the_build_directory(self):
        self.both("project/.build/data.json")

    def test_toolchain(self):
        self.both("toolchain/lib/Init.olean", reason="toolchain, Python or tools")

    def test_tool(self):
        self.check(lambda: self.tool("llc", "echo llc 2"), dict(a="ok", b="ok"), "toolchain, Python or tools")

    def test_a_new_tool(self):
        self.check(lambda: self.tool("z3", "true"), dict(a="ok", b="ok"), "toolchain, Python or tools")

    def test_shared_library_of_a_tool(self):
        self.both("lib/libLLVM.so", reason="toolchain, Python or tools")

    def test_variable(self):
        self.check(lambda: self.env.update(GMIR_LEAN_SECONDS="5"), dict(a="ok", b="ok"), "variable GMIR_LEAN_SECONDS")

    def test_library_cache(self):
        cache = self.put("cache/entry", "1").parent
        self.env["GMIR_LIBRARY_CACHE"] = str(cache)
        self.both("cache/entry", "2", "toolchain, Python or tools")

    def test_library_cache_in_the_scratch_directory(self):
        cache = self.put("project/.build/phase9/cache/entry", "1").parent
        self.env["GMIR_LIBRARY_CACHE"] = str(cache)
        self.both("project/.build/phase9/cache/entry", "2", "toolchain, Python or tools")

    def test_commit(self):
        self.check(lambda: self.git("commit", "-q", "--allow-empty", "-m", "second"), dict(a="ok", b="ok"), "commit")

    def test_the_tests_of_another_group(self):
        self.check(lambda: self.module("region_a", body="self.assertTrue(True)"), dict(a="ok", b="reused"),
                   "tests/test_region_a.py")

    def test_command(self):
        def change():
            self.jobs["b"] = "test_region_b"
        self.check(change, dict(a="reused", b="ok"))

    def test_the_variables_of_the_session_do_not_reach_a_group(self):
        self.module("region_a", body="import os; self.assertNotIn('CLAUDE_X', os.environ); "
                                   "self.assertEqual(os.environ['GMIR_X'], '1')")
        self.env.update(CLAUDE_X="1", GMIR_X="1")
        self.go()
        self.env["CLAUDE_X"] = "2"
        self.assertEqual(self.go(), dict(a="reused", b="reused"))


class Documents(Project):
    def test_a_document_is_an_input_of_its_readers_only(self):
        self.module("region_a", body="self.assertTrue(open('docs/page.md').read())")
        self.module("region_c", body="import subprocess; subprocess.run(['cat', 'README.md'], check=True)")
        self.jobs["c"] = "test_region_c.T.test_x"
        self.go()
        self.put("project/docs/page.md", "new\n")
        self.assertEqual(self.go(), dict(a="ok", b="reused", c="reused"))
        self.assertIn("changed: docs/page.md", self.out)
        self.put("project/README.md", "new\n")
        self.assertEqual(self.go(), dict(a="reused", b="reused", c="ok"))
        self.put("project/docs/new.md", "new\n")
        self.assertEqual(set(self.go().values()), {"ok"})

    def test_a_group_that_reads_a_document_can_fail_after_the_change(self):
        self.module("region_a", body="self.assertEqual(open('docs/page.md').read(), 'page\\n')")
        self.go()
        self.put("project/docs/page.md", "wrong\n")
        self.assertEqual(self.go(code=1), dict(a="FAIL", b="reused"))

    def test_an_open_counts_for_each_group_at_that_time(self):
        self.module("region_a", body="import time; time.sleep(3)")
        self.module("region_b", body="import time; time.sleep(1); open('docs/page.md').close()")
        self.go(jobs=2)
        self.put("project/docs/page.md", "new\n")
        self.assertEqual(self.go(), dict(a="ok", b="ok"))

    def test_another_test_module(self):
        self.module("region_a", head="import test_region_b")
        self.go()
        self.module("region_b", body="self.assertTrue(True)")
        self.assertEqual(self.go(), dict(a="ok", b="ok"))

    def test_another_test_module_through_its_bytecode(self):
        source = self.module("region_b")
        subprocess.run([sys.executable, "-S", "-m", "py_compile", source], check=True, env=self.env)
        self.assertTrue(list((self.root / "tests/__pycache__").iterdir()))
        self.module("region_a", head="import test_region_b")
        self.go()
        self.module("region_b", body="self.assertTrue(True)")
        self.assertEqual(self.go(), dict(a="ok", b="ok"))

    def test_scratch_files(self):
        self.put("project/.build/phase9/notes.md", "1")
        self.module("region_a", body="import os; p = '.build' + os.sep + 'phase' + '9'; open(p + '/notes.md').close()")
        self.assertEqual(self.go(), dict(a="ok", b="ok"))
        self.assertIn("not recorded: a program opened .build/phase9/notes.md", self.out)
        self.put("project/.build/phase9/notes.md", "2")
        self.assertEqual(self.go(), dict(a="ok", b="reused"))

    def test_the_existence_of_a_scratch_file(self):
        body = "import os; p = '.build' + os.sep + 'phase' + '9'; self.assertFalse(os.path.exists(p + '/notes.md'))"
        self.module("region_a", body=body)
        self.go()
        self.assertEqual(self.go(), dict(a="reused", b="reused"))
        path = self.put("project/.build/phase9/notes.md", "")
        self.assertEqual(self.go(code=1), dict(a="FAIL", b="ok"))
        path.unlink()
        self.go()
        path.mkdir()
        self.assertEqual(self.go(code=1), dict(a="FAIL", b="ok"))

    def test_the_existence_of_a_file_beside_the_logs_and_records(self):
        for folder in (self.logs, self.records):
            with self.subTest(folder):
                path = folder / "notes.log"
                self.module("region_a", body=f"import os; self.assertFalse(os.path.exists({str(path)!r}))")
                self.go()
                self.assertEqual(self.go()["a"], "reused")
                path.write_text("")
                self.assertEqual(self.go(code=1)["a"], "FAIL")
                path.unlink()

    def test_an_outside_file_that_only_a_test_without_review_knows(self):
        marker = self.top / "marker"
        self.module("region_a", body=f"import os; self.assertFalse(os.path.exists({str(marker)!r}))", reviewed=False)
        for _ in range(2):
            self.assertEqual(self.go()["a"], "ok")
            self.assertIn("not recorded: test_region_a is not reviewed for reuse", self.out)
        marker.write_text("")
        self.assertEqual(self.go(code=1), dict(a="FAIL", b="reused"))

    def test_a_change_ends_the_review(self):
        self.module("region_a", head="import helper")
        helper = self.put("project/tests/helper.py", "")
        self.review()
        self.go()
        self.assertEqual(self.go(), dict(a="reused", b="reused"))
        for path in (helper, self.root / "tests/test_region_a.py"):
            with self.subTest(path):
                old = path.read_text()
                path.write_text(old + "# new\n")
                for _ in range(2):
                    self.assertEqual(self.go()["a"], "ok")
                    self.assertIn(f"not recorded: tests/{path.name} is not reviewed in its present form", self.out)
                self.review()
                self.go()
                self.assertEqual(self.go(), dict(a="reused", b="reused"))

    def test_a_source_that_can_look_outside_needs_a_review(self):
        for text, reason in (("P = Path.home() / 'x'\n", "names a path outside the tree"),
                             ("P = '/tmp/x'\n", "names a path outside the tree"),
                             ("P = ROOT / '.build' / 'phase9/x'\n", "names the scratch directory"),
                             ("P = p.stat().st_size\n", "asks for the size or time of a file")):
            with self.subTest(text):
                self.put("project/integration/other.py", text)
                self.go()
                self.assertEqual(self.go(), dict(a="ok", b="ok"))
                self.assertIn(f"integration/other.py {reason} and is not reviewed", self.out)
        with open(self.root / "tests/run_groups.reviewed", "a") as f:
            f.write(hashlib.sha256(text.encode()).hexdigest() + " integration/other.py\n")
        self.go()
        self.assertEqual(self.go(), dict(a="reused", b="reused"))

    def test_the_git_index(self):
        self.module("region_a", body="import subprocess; subprocess.run(['git', 'status'], check=True)")
        self.go()
        self.assertIn("a program read the Git index", self.out)
        self.assertEqual(self.go()["a"], "ok")


class Incomplete(Project):
    """Only a complete pass makes a record."""

    def test_failure(self):
        self.module("region_a", body="self.fail()")
        for _ in range(2):
            self.assertEqual(self.go(code=1)["a"], "FAIL")
            self.assertEqual(self.saved(), ["b"])
        self.module("region_a")
        self.assertEqual(self.go(), dict(a="ok", b="reused"))

    def test_timeout(self):
        self.module("region_a", body="import time; time.sleep(60)")
        for _ in range(2):
            self.assertEqual(self.go("--timeout", "3", code=1)["a"], "FAIL")
            self.assertIn("timeout after 3 s", self.out)
            self.assertEqual(self.saved(), ["b"])

    def test_a_timeout_ends_all_processes(self):
        pid = self.top / "pid"
        self.module("region_a", head="import subprocess",
                    body=f"subprocess.run('echo $$ > {pid}; sleep 60; true', shell=True)")
        self.go("--timeout", "3", code=1)
        time.sleep(0.5)
        self.assertFalse(Path(f"/proc/{pid.read_text().strip()}").exists())

    def test_interrupt(self):
        started = self.top / "started"
        self.module("region_b", body=f"import time; open({str(started)!r}, 'w').close(); time.sleep(60)")
        self.jobs["c"] = "test_region_a.T.test_x"
        run = subprocess.Popen(self.command(), cwd=self.root, env=self.env, stdout=subprocess.PIPE, text=True)
        for _ in range(600):
            if started.exists():
                break
            time.sleep(0.1)
        run.send_signal(signal.SIGTERM)
        out = run.communicate(timeout=60)[0]
        self.assertEqual(run.returncode, 130, out)
        self.assertIn("FAIL b", out)
        self.assertIn("FAIL c", out)
        self.assertEqual(self.saved(), ["a"])

    def test_skip(self):
        self.module("region_a", body="self.skipTest('no llc')")
        self.go()
        self.assertIn("not recorded: unexpected skip", self.out)
        self.assertEqual(self.go(), dict(a="ok", b="reused"))

    def test_another_test_skips_itself(self):
        """The number of skips stays the same, but another test skips itself."""
        path = self.module("region_a")
        for first, second in (("self.skipTest('known')", "pass"), ("pass", "self.skipTest('new')")):
            path.write_text(TEST.format(head="", body=first) + f"\n    def test_y(self):\n        {second}\n")
            self.review()
            self.jobs["a"] = "test_region_a.T.test_x test_region_a.T.test_y"
            for _ in range(2):
                self.assertEqual(self.go()["a"], "ok")
                self.assertIn("not recorded: unexpected skip (OK (skipped=1))", self.out)

    def test_expected_failure(self):
        path = self.module("region_a", body="self.fail()")
        path.write_text(path.read_text().replace("    def test_x", "    @unittest.expectedFailure\n    def test_x"))
        self.go()
        self.assertEqual(self.go(), dict(a="ok", b="reused"))

    def test_a_group_changes_a_source(self):
        self.module("region_a", body="open('integration/code.py', 'a').write('#')")
        self.go()
        self.assertIn("not recorded: the inputs changed during the run", self.out)
        self.assertNotIn("a", self.saved())

    def test_a_change_that_is_reverted_during_the_run(self):
        self.module("region_a", body="""
            from pathlib import Path
            p = Path('integration/code.py')
            old = p.read_text()
            p.write_text('')
            p.write_text(old)""")
        self.go()
        self.assertEqual(self.go(), dict(a="ok", b="reused"))

    def test_a_document_changes_after_the_group_read_it(self):
        self.module("region_a", body="open('docs/page.md').read(); open('docs/page.md', 'w').write('new')")
        self.go()
        self.assertIn("not recorded: the inputs changed during the run", self.out)
        self.assertEqual(self.go(), dict(a="ok", b="reused"))

    def test_a_document_that_no_group_reads_changes_during_the_run(self):
        self.module("region_a", body="import time; time.sleep(3)")
        run = subprocess.Popen(self.command(), cwd=self.root, env=self.env, stdout=subprocess.PIPE, text=True)
        time.sleep(1.5)
        os.replace(self.put("other", "new"), self.root / "docs/page.md")
        run.communicate(timeout=60)
        self.assertEqual(self.go(), dict(a="reused", b="reused"))

    def test_bytecode_of_the_sources_is_not_a_change(self):
        # `gmir` starts Python with -E, which ignores PYTHONDONTWRITEBYTECODE.
        self.module("region_a", body="""
            import subprocess, sys
            subprocess.run([sys.executable, '-E', '-S', '-c',
                            'import sys; sys.path.insert(0, "integration"); import code_user'], check=True)""")
        self.go()
        self.assertTrue(list((self.root / "integration/__pycache__").glob("code_user*")))
        self.assertEqual(self.go(), dict(a="reused", b="reused"))

    def test_bytecode_without_a_check_of_the_source_is_an_input(self):
        self.go()
        subprocess.run([sys.executable, "-S", "-m", "compileall", "-q", "--invalidation-mode", "unchecked-hash",
                        "integration"], cwd=self.root, env=self.env, check=True)
        self.assertEqual(self.go(), dict(a="ok", b="ok"))


class Records(Project):
    def test_damaged_records(self):
        def edit(path, key, value):
            data = json.loads(path.read_text())
            data["body"][key] = value
            path.write_text(json.dumps(data))
        damages = {
            "cut": lambda r, log: r.write_text(r.read_text()[:-40]), "empty": lambda r, log: r.write_text(""),
            "other type": lambda r, log: r.write_text("[]"), "edited": lambda r, log: edit(r, "seconds", 7),
            "other base": lambda r, log: edit(r, "base", "0" * 64), "no log": lambda r, log: log.unlink(),
            "edited log": lambda r, log: log.write_text("OK\n"),
            "record of b": lambda r, log: shutil.copy(next(self.records.glob("b.*.json")), r)}
        self.go()
        for name, damage in damages.items():
            with self.subTest(name):
                path, = self.records.glob("a.*.json")
                damage(path, path.with_suffix(".log"))
                self.assertEqual(self.go(), dict(a="ok", b="reused"))
                self.assertIn("the record is damaged", self.out)
                self.assertEqual(self.go(), dict(a="reused", b="reused"))

    def test_an_unfinished_write_is_not_a_record(self):
        self.go()
        path, = self.records.glob("a.*.json")
        path.rename(self.records / ".new-x")
        self.assertEqual(self.go(), dict(a="ok", b="reused"))

    def test_old_records_are_removed(self):
        for k in range(6):
            self.put("project/integration/code.py", f"VALUE = {k}\n")
            self.go()
        self.assertEqual(len(list(self.records.glob("a.*.json"))), 4)
        self.assertEqual(len(list(self.records.iterdir())), 16)


class Kinds(Project):
    def test_always(self):
        self.put("project/tests/test_region_c.py",
                 TEST.format(head="", body="pass").replace("test_x", "test_strict_replay"))
        self.module("region_mutants")
        self.module("live_pr", reviewed=False)
        self.jobs = {"a": "test_region_c.T.test_strict_replay", "b": "test_region_mutants.T.test_x",
                     "c": "test_region_c", "d": "test_live_pr.T.test_x", "leanchecker": "GMIR.A RegionCore"}
        for _ in range(2):
            self.assertEqual(set(self.go().values()), {"ok"})
        self.assertEqual(self.saved(), [])
        self.assertIn("not recorded: library audit", self.out)
        self.assertIn("test_region_mutants.T.test_x is about replay", self.out)

    def test_a_test_that_reaches_replay_or_tampering_always_runs(self):
        helper = """
            import subprocess
            def check(path): subprocess.run(['true', 'replay', '--strict'], check=True)
            def damage(doc): return forged(doc)
            def forged(doc): return doc
            """
        self.put("project/tests/fixture.py", textwrap.dedent(helper))
        reached = dict(
            string="class T(unittest.TestCase):\n    def test_x(self): self.assertTrue('--strict')\n",
            helper="import fixture as fx\nclass T(unittest.TestCase):\n    def test_x(self): fx.check('x')\n",
            chain="from fixture import damage\nclass T(unittest.TestCase):\n    def test_x(self): damage({})\n",
            method="class T(unittest.TestCase):\n    def go(self): self.replayed = 1\n"
                   "    def test_x(self): self.go()\n",
            setup="import fixture\nclass T(unittest.TestCase):\n    @classmethod\n    def setUpClass(cls): "
                  "fixture.check('x')\n    def test_x(self): pass\n",
            base="import fixture\nclass B(unittest.TestCase):\n    def setUp(self): fixture.check('x')\n"
                 "class T(B):\n    def test_x(self): pass\n",
            module="import fixture\ndef setUpModule(): fixture.check('x')\n"
                   "class T(unittest.TestCase):\n    def test_x(self): pass\n",
            table="CASES = ['tamper']\nclass T(unittest.TestCase):\n    def test_x(self): len(CASES)\n")
        for name, code in reached.items():
            self.put(f"project/tests/test_{name}.py", "import unittest\n" + code)
        # The module knows the helper, but the test does not reach it.
        self.put("project/tests/test_other.py", "import unittest\nimport fixture\nclass R(unittest.TestCase):\n"
                 "    def test_y(self): fixture.check('x')\nclass T(unittest.TestCase):\n    def test_x(self): "
                 "'Not about replay.'\n")
        self.review()
        self.jobs = {name: f"test_{name}.T.test_x" for name in (*reached, "other")}
        self.jobs |= dict(all="test_other", part="test_other.R", inherited="test_base.T")
        self.go(jobs=4)
        self.assertEqual(self.saved(), ["other"], self.out)
        self.assertEqual({k for k, v in self.go(jobs=4).items() if v == "reused"}, {"other"})

    def test_a_lean_file_depends_on_the_compiled_modules(self):
        self.jobs = {"a": "test_region_a.T.test_x", "lean-RegionOne": "tests/RegionOne.lean"}
        self.go()
        self.put("project/integration/code.py", "VALUE = 2\n")
        self.put("project/docs/new.md", "")
        self.assertEqual(self.go(), {"a": "ok", "lean-RegionOne": "reused"})
        self.put("project/.lake/build/lib/lean/GMIR/A.olean", "new")
        self.assertEqual(set(self.go().values()), {"ok"})
        self.put("project/tests/RegionOne.lean", "import GMIR.A\n-- new\n")
        self.assertEqual(self.go(), {"a": "reused", "lean-RegionOne": "ok"})
        self.put("project/lean-toolchain", "other\n")
        self.assertEqual(set(self.go().values()), {"ok"})

    def test_a_lean_file_that_can_read_files_always_runs(self):
        self.jobs = {"lean-RegionOne": "tests/RegionOne.lean"}
        for name, text in (("project/tests/RegionOne.lean", "#eval IO.FS.readFile \"x\"\n"),
                           ("project/GMIR/A.lean", "def f := IO.FS.readFile \"x\"\n")):
            with self.subTest(name):
                old = (self.top / name).read_text()
                self.put(name, text)
                for _ in range(2):
                    self.assertEqual(set(self.go().values()), {"ok"})
                    self.assertIn(f"not recorded: {name.removeprefix('project/')} reads a file in Lean", self.out)
                self.put(name, old)

    def test_a_lean_file_with_sorry_fails(self):
        self.jobs = {"lean-RegionOne": "tests/RegionOne.lean"}
        self.put("project/tests/RegionOne.lean", "'f' depends on axioms: [sorryAx]\n")
        self.assertEqual(self.go(code=1), {"lean-RegionOne": "FAIL"})
        self.assertEqual(self.go("--full", code=1), {"lean-RegionOne": "FAIL"})

    def test_serial_groups_run_last(self):
        self.jobs = {"b-production": self.jobs["b"], "a": self.jobs["a"]}
        self.go("--serial=-production$", jobs=4)
        self.assertLess(self.out.index("ok   a "), self.out.index("ok   b-production "))

    def test_groups_that_read_the_git_index_do_not_disturb_the_others(self):
        self.module("region_isolated_core", body="import subprocess; subprocess.run(['git', 'status'], check=True)")
        self.module("region_a", body="import time; time.sleep(2)")
        self.jobs = {"index": "test_region_isolated_core.T.test_x", "a": self.jobs["a"]}
        self.go(jobs=2)
        self.assertLess(self.out.index("ok   a "), self.out.index("ok   index "))
        self.assertEqual(self.go(jobs=2)["a"], "reused")
        self.go("--full", jobs=2)
        self.assertLess(self.out.index("ok   index "), self.out.index("ok   a "))

    def test_wrong_lists(self):
        for jobs in ({}, {"a/b": "test_region_a"}, {"a": ""}, {"a": "tests/RegionOne.lean tests/B.lean"}):
            with self.subTest(jobs):
                self.jobs = jobs
                run = subprocess.run(self.command(), cwd=self.root, env=self.env, capture_output=True)
                self.assertNotEqual(run.returncode, 0)

    def test_no_lean(self):
        (self.bin / "lean").unlink()
        self.assertEqual(self.go(), dict(a="ok", b="ok"))
        self.assertIn("reuse is off, the inputs are not known", self.out)
        self.assertEqual(self.saved(), [])


class Policy(unittest.TestCase):
    """The exceptions in the runner agree with this repository."""

    @classmethod
    def setUpClass(cls):
        cls.files = subprocess.run(["git", "ls-files", "--cached", "--others", "--exclude-standard"],
                                   cwd=run_groups.ROOT, capture_output=True, text=True, check=True).stdout.splitlines()
        cls.files = [f for f in cls.files if (run_groups.ROOT / f).is_file()]

    def test_only_documents_and_tests_are_watched(self):
        for name in self.files:
            document = name == "README.md" or name.startswith("docs/")
            test = re.fullmatch(r"(region-core/)?tests/(test_\w+\.py|Region\w+\.lean)", name)
            review = name == run_groups.REVIEWED
            self.assertEqual(bool(run_groups.WATCHED.fullmatch(name)), bool(document or test or review), name)
        for name in ("tests/region_fixtures.py", "tests/flag_cases.py", "tests/run_groups.py", "lakefile.toml",
                     "integration/README.md", ".build/phase26/a", ".lake/build/bin/gmir"):
            self.assertFalse(run_groups.WATCHED.fullmatch(name), name)

    def test_the_library_reads_no_files(self):
        contents = run_groups.Contents()
        library = {name for name in self.files if re.match(r"(GMIR|AMDGCN|region-core/lean)\b", name)
                   and run_groups.LEAN_IO in contents(run_groups.ROOT / name)[1]}
        self.assertEqual(library, run_groups.LIBRARY)

    def test_the_reviewed_files_exist(self):
        for name in (tests := run_groups.Tests()).reviewed:
            self.assertTrue((run_groups.ROOT / name).is_file(), name)
        self.assertLessEqual(tests.reusable, set(tests.reviewed))

    def test_groups_that_always_run(self):
        tests = run_groups.Tests()
        discovery, binding = "test_region_discovery.RD0", "test_region_lean_binding.LeanBinding.test_a_"
        for what in ("GMIR.Program RegionCore", "tests/Trust.lean", "test_forgery", "test_region_hardening",
                     "test_region_loop_mutants", "test_logic_audit", "test_pr_service", "test_region_replay",
                     discovery + "7.test_RD07_each_forgery_is_rejected_by_the_named_check",
                     discovery + "8.test_RD08_a_dropped_step_or_relation_fails",
                     discovery + "8.test_RD08_replay_needs_no_search_module",
                     binding + "relabelled_conclusion", binding + "wrong_proposal_for_a_correct_program",
                     "test_region_incremental.Incremental.test_one_of_32_independent_distinct_regions_changes",
                     "test_region_realign.Realign.test_after_a_refused_plan_the_next_plan_gives_the_theorem",
                     "test_autoalign.Search.test_lean_refuses_a_solution_with_a_changed_relation",
                     "test_region_baseline.RealInputs.test_real_changes", "test_regions.Batch.test_strict_replay",
                     "test_shifts.Meaning.test_the_theorems", "test_divisions.Meaning.test_the_theorems",
                     "test_region_choice.Lean.test_theorems", "test_region_choice.Lean.test_refutations",
                     "test_regions", "test_flags.Production", "test_shifts.Production", "test_control.Production",
                     "test_divisions.Production.test_evidence_about_another_division_is_rejected"):
            with self.subTest(what):
                self.assertTrue(run_groups.Job("x " + what).always(tests))
        self.assertIsNone(run_groups.Job("x tests/RegionShifts.lean").always(tests))


del Project

if __name__ == "__main__":
    unittest.main()
