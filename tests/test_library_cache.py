"""The library cache of the tests (integration/library_cache.py).

`Production` runs the real commands and needs the compiled library.
GMIR_TEST_LIBRARY_CACHE alone is the first mode. GMIR_TEST_LIBRARY_CACHE_REPLAY=1 with it is the second.
"""
import ast
from concurrent.futures import ThreadPoolExecutor
import functools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

import region_fixtures as fx
import library_isolation
from library_cache import REPLAY, VARIABLE

ROOT = fx.ROOT
# A copy of the environment when the module or the class is read. Isolation that starts later cannot change it.
COPY = re.compile(r"\*\*os\.environ\b|dict\(os\.environ\b|os\.environ\.copy\(")
# The only calls that a setUp can make if a decorator of the test method is the isolation.
SAFE = ("TemporaryDirectory", "addCleanup", "Path")


def named(node, name):
    """True if `node` is a call of, or a reference to, `name` or `<module>.name`."""
    node = node.func if isinstance(node, ast.Call) else node
    return (node.attr if isinstance(node, ast.Attribute) else getattr(node, "id", None)) == name


@functools.cache
def imported_strict(module):
    """strict_names() of the module-level functions of another test module, without the functions that it imports."""
    tree = ast.parse((ROOT / "tests" / f"{module}.py").read_text())
    return strict_names(tree, ()) & {n.name for n in tree.body if isinstance(n, ast.FunctionDef)}


def strict_names(tree, imports=(ast.ImportFrom,)):
    """The names of the functions of a module whose source matches library_isolation.CONTENT, or that call such
    a function (also indirectly). A function that the module imports from another test module counts too, under the
    name that it has here. The match is by name, so it can only find more functions."""
    defs = {}
    for n in ast.walk(tree):
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)):
            defs.setdefault(n.name, []).append(n)
    marked = {k for k, v in defs.items() if any(library_isolation.CONTENT.search(ast.unparse(d)) for d in v)}
    for n in ast.walk(tree):
        if isinstance(n, imports) and (n.module or "").startswith("test_"):
            strict = imported_strict(n.module)
            marked |= {a.asname or a.name for a in n.names if a.name in strict}
    calls = {k: {c for d in v for c in ast.walk(d) if isinstance(c, ast.Call)} for k, v in defs.items()}
    while True:
        more = {k for k in defs if k not in marked and any(named(c, m) for c in calls[k] for m in marked)}
        if not more:
            return marked
        marked |= more


def isolation(text, listed=()):
    """Return (True if `setUpModule` isolates the module, the problems) of the source of one test module.

    A problem is a protected test (see tests/library_isolation.py) that can run with a variable of the cache.
    `listed` holds the names of tests that are protected because library_isolation.LISTED has them.
    """
    tree = ast.parse(text)
    top = {n.name: n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
    setup = top.get("setUpModule")
    body = [s for s in setup.body if not (isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant))] \
        if setup else []
    module = bool(body) and isinstance(body[0], ast.Expr) and named(body[0].value, "real_library_checks")
    classes = {n: c for n, c in top.items() if isinstance(c, ast.ClassDef)}
    strict = strict_names(tree)
    everything = setup is not None and "setUpModule" in strict

    def ancestors(cls):
        """The class and its bases in this module, and False if a base is elsewhere and can have setUpClass."""
        seen, known, waiting = [], True, [cls]
        while waiting:
            c = waiting.pop()
            seen.append(c)
            for base in c.bases:
                name = ast.unparse(base)
                if name in classes:
                    waiting.append(classes[name])
                elif name not in ("unittest.TestCase", "TestCase", "object"):
                    known = False
        return seen, known

    problems = []
    for statement in [s for s in tree.body if not isinstance(s, (ast.FunctionDef, ast.ClassDef))] + \
            [s for c in classes.values() for s in c.body if not isinstance(s, ast.FunctionDef)]:
        if COPY.search(ast.unparse(statement)):
            problems.append(f"line {statement.lineno}: the environment is copied before a test starts")
    def checks(node):
        return bool(library_isolation.CONTENT.search(ast.unparse(node))) or any(
            isinstance(c, ast.Call) and named(c, m) for c in ast.walk(node) for m in strict)

    for cls in classes.values():
        family, known = ancestors(cls)
        marked = any(named(d, "real_library_check") for c in family for d in c.decorator_list)
        # setUpClass and setUp run before the test method, so a decorator of the method cannot cover them. A
        # setUp that only makes a temporary folder (SAFE) cannot make evidence.
        before = [f for c in family for f in c.body if isinstance(f, ast.FunctionDef) and (
            f.name == "setUpClass" or f.name == "setUp" and not all(
                any(named(n, k) for k in SAFE) for n in ast.walk(f) if isinstance(n, ast.Call)))]
        early = not known or bool(before)
        whole = everything or any(f.name == "setUpClass" and checks(f) for f in before)
        for c in family:
            for f in c.body:
                if not (isinstance(f, ast.FunctionDef) and f.name.startswith("test_")):
                    continue
                if not (whole or f.name in listed or f.name in strict
                        or library_isolation.PROTECTED.search(f.name)):
                    continue
                own = any(named(d, "real_library_check") for d in f.decorator_list)
                # A setUpModule that does not start with the isolation can make evidence first.
                if not (module or (marked and setup is None) or (own and not early and setup is None)):
                    problems.append(f"{cls.name}.{f.name}")
    return module, sorted(set(problems))


class Isolation(unittest.TestCase):
    """Each test about strict replay, tampering, forgery, damage or the audit makes a real library check."""

    def test_the_scan_finds_each_gap(self):
        head = "import os, unittest\nimport region_fixtures as fx\nfrom library_isolation import real_library_check\n"
        cases = {
            "class A(unittest.TestCase):\n    def test_strict_replay(self): pass\n": ["A.test_strict_replay"],
            "class A(unittest.TestCase):\n    @real_library_check\n    def test_tamper(self): pass\n": [],
            # setUpClass makes the evidence before the decorated method starts.
            "class A(unittest.TestCase):\n    @classmethod\n    def setUpClass(cls): pass\n"
            "    @real_library_check\n    def test_tamper(self): pass\n": ["A.test_tamper"],
            "class M:\n    @classmethod\n    def setUpClass(cls): pass\n    def test_replay(self): pass\n"
            "class B(M, unittest.TestCase):\n    pass\n": ["B.test_replay", "M.test_replay"],
            "@real_library_check\nclass M:\n    @classmethod\n    def setUpClass(cls): pass\n"
            "    def test_replay(self): pass\nclass B(M, unittest.TestCase):\n    pass\n": [],
            # A base class of another module can have a setUpClass.
            "from other import Base\nclass A(Base):\n    @real_library_check\n    def test_forged(self): pass\n":
                ["A.test_forged"],
            "def setUpModule():\n    fx.real_library_checks()\n"
            "class A(unittest.TestCase):\n    def test_audit(self): pass\n": [],
            # setUpModule makes evidence before the isolation.
            "def setUpModule():\n    make()\n    fx.real_library_checks()\n"
            "class A(unittest.TestCase):\n    @real_library_check\n    def test_audit(self): pass\n": ["A.test_audit"],
            "ENV = {**os.environ}\nclass A(unittest.TestCase):\n    @real_library_check\n"
            "    def test_damaged(self): pass\n": ["line 4: the environment is copied before a test starts"],
            "class A(unittest.TestCase):\n    def test_other(self): pass\n": [],
            # The content of a test, not its name: a strict replay, a replay command, a rejection.
            "class A(unittest.TestCase):\n    def test_a(self):\n        region_replay.strict(out)\n": ["A.test_a"],
            "class A(unittest.TestCase):\n    def test_a(self):\n        self.cli('replay', path)\n": ["A.test_a"],
            "class A(unittest.TestCase):\n    def test_a(self):\n        run = gmir('verify', '--pr', 7)\n":
                ["A.test_a"],
            "class A(unittest.TestCase):\n    def test_a(self):\n        with self.assertRaises(proof.Rejected):\n"
            "            go()\n": ["A.test_a"],
            "class A(unittest.TestCase):\n    def test_a(self):\n        logic_audit.main([])\n": ["A.test_a"],
            # A field `replay` of a result is not a replay.
            "class A(unittest.TestCase):\n    def test_a(self):\n        x = row['replay']\n": [],
            # A helper that replays, also through a second helper.
            "def helper():\n    region_replay.strict(out)\ndef outer():\n    helper()\n"
            "class A(unittest.TestCase):\n    def test_a(self):\n        outer()\n": ["A.test_a"],
            "class A(unittest.TestCase):\n    def reject(self, body):\n        self.cli('replay', body, code=1)\n"
            "    def test_a(self):\n        self.reject({})\n": ["A.test_a"],
            "class A(unittest.TestCase):\n    def reject(self, body):\n        self.cli('replay', body, code=1)\n"
            "    @real_library_check\n    def test_a(self):\n        self.reject({})\n": [],
            # A strict replay of another test module, under its name there and under another name.
            "from test_region_report import environment, replay\n"
            "class A(unittest.TestCase):\n    def test_a(self):\n        replay(out)\n": ["A.test_a"],
            "from test_region_report import replay as again\nclass A(unittest.TestCase):\n    @classmethod\n"
            "    def setUpClass(cls):\n        again(out)\n    def test_a(self): pass\n": ["A.test_a"],
            "from test_region_report import environment\n"
            "class A(unittest.TestCase):\n    def test_a(self):\n        environment({})\n": [],
            # `replay` of the worker is another function.
            "from worker import replay\nclass A(unittest.TestCase):\n    def test_a(self):\n        replay(out)\n": [],
            # A setUpClass that replays protects each test of its class.
            "class A(unittest.TestCase):\n    @classmethod\n    def setUpClass(cls):\n        region_replay.strict(o)\n"
            "    def test_a(self): pass\n": ["A.test_a"],
            # A setUp that only makes a folder allows the decorator of the method. Another setUp does not.
            "class A(unittest.TestCase):\n    def setUp(self):\n        tmp = tempfile.TemporaryDirectory()\n"
            "        self.addCleanup(tmp.cleanup)\n        self.root = Path(tmp.name)\n"
            "    @real_library_check\n    def test_strict(self): pass\n": [],
            "class A(unittest.TestCase):\n    def setUp(self):\n        self.out = gmir('diff', a, b)\n"
            "    @real_library_check\n    def test_strict(self): pass\n": ["A.test_strict"],
        }
        for body, expected in cases.items():
            with self.subTest(body):
                self.assertEqual(isolation(head + body)[1], expected)
        # A test of the list, with an ordinary name and body.
        listed = "class A(unittest.TestCase):\n    def test_a(self): pass\n"
        self.assertEqual(isolation(head + listed, {"test_a"})[1], ["A.test_a"])

    def test_a_module_loads_as_a_package_and_from_tests(self):
        """`python3 -m unittest tests.<module>` and `unittest discover -s tests` both find library_isolation."""
        form = re.compile(r"(?m)^if __package__:.*\n    from \.library_isolation import (.+)\n"
                          r"else:\n    from library_isolation import \1$")
        count = 0
        for path in sorted((ROOT / "tests").glob("test_*.py")):
            text = path.read_text()
            # Each decorator has its name: `real_library_check` from the import below, `fx.` from region_fixtures.
            used = {ast.unparse(d) for n in ast.walk(ast.parse(text))
                    if isinstance(n, (ast.FunctionDef, ast.ClassDef)) for d in n.decorator_list}
            with self.subTest(path.name):
                if "fx.real_library_check" in used:
                    self.assertRegex(text, r"(?m)^import region_fixtures as fx$")
                if "real_library_check" in used:
                    self.assertIn("library_isolation import", text)
            if path.name == "test_library_cache.py" or "library_isolation" not in text:
                continue
            count += 1
            with self.subTest(path.name):
                self.assertRegex(text, form)
                self.assertNotRegex(text, r"(?m)^(from|import) library_isolation")
        self.assertGreater(count, 20)
        # Modules that load as a package also at the base of the stage.
        names = ("test_cli", "test_opcheck", "test_analysis", "test_worker", "test_review", "region_fixtures")
        code = "import importlib\nfor m in %r:\n    importlib.import_module('tests.' + m)\n" % (names,)
        run = subprocess.run([sys.executable, "-B", "-S", "-c", code], cwd=ROOT, capture_output=True, text=True,
                             timeout=120)
        self.assertEqual(run.returncode, 0, run.stderr)

    def test_the_measured_group_is_ordinary(self):
        """The tests of tests/bench_library_cache.py are not protected, and nothing turns their cache off."""
        import bench_library_cache
        for name in bench_library_cache.GROUP:
            module, cls, test = name.split(".")
            path = ROOT / "tests" / f"{module}.py"
            text = path.read_text()
            bare = re.sub(r"(?m)^ *@(fx\.)?real_library_check\n", "", text)
            with self.subTest(name):
                self.assertNotEqual(bare, text)  # The module has protected tests.
                self.assertNotIn(f"{cls}.{test}",
                                 isolation(bare, library_isolation.LISTED.get(module, ()))[1])
                self.assertFalse(isolation(text)[0])
                node = next(n for n in ast.parse(text).body if isinstance(n, ast.ClassDef) and n.name == cls)
                method = next(f for f in node.body if isinstance(f, ast.FunctionDef) and f.name == test)
                self.assertEqual(node.decorator_list + method.decorator_list, [])

    def test_each_listed_test_exists(self):
        """library_isolation.LISTED names no test that is gone."""
        found = library_isolation.LISTED
        self.assertEqual(sum(map(len, found.values())), 26)
        self.assertLessEqual({"test_binding", "test_export_and_kernel"}, found["test_cli"])
        self.assertIn("test_directions_and_adapters", found["test_pipeline"])
        for module, names in found.items():
            text = (ROOT / "tests" / f"{module}.py").read_text()
            for name in names:
                with self.subTest(module=module, name=name):
                    self.assertRegex(text, rf"\n    def {name}\(self")


class Production(unittest.TestCase):
    """The commands with the real library. A reuse is visible in the report and is not a check."""

    def setUp(self):
        # Each test has its own cache, so the tests can run at the same time.
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for side, body in zip(("before", "after"), fx.pairs()["two_adjacent"], strict=True):
            (self.root / (side + ".mir")).write_text(fx.module(dict(neutral=body)))

    def environment(self, first=True, second=False, **extra):
        env = {k: v for k, v in os.environ.items() if k not in (VARIABLE, REPLAY, "GMIR_CACHE")}
        if first:
            env[VARIABLE] = str(self.root / "cache")
        if second:
            env[REPLAY] = "1"
        return {**env, **extra}

    def gmir(self, *args, env=None, code=0):
        run = subprocess.run([ROOT / ".lake/build/bin/gmir", *map(str, args)], cwd=ROOT,
                             env=env or self.environment(), capture_output=True, text=True)
        self.assertEqual(run.returncode, code, run.stderr or run.stdout)
        return json.loads(run.stdout) if code == 0 else run.stderr

    def diff(self, name, **kw):
        """Return (checks, all reuses, reuses of the replay) of one `gmir diff`. The two reports agree."""
        out = self.root / name
        self.gmir("diff", self.root / "before.mir", self.root / "after.mir", "--output", out, **kw)
        report = json.loads((out / "report.json").read_text())
        self.assertEqual(report["functions"]["neutral"]["status"], "PROVED")
        counts = tuple(map(report.get, ("libraryChecks", "libraryReuses", "libraryReplayReuses")))
        self.assertEqual(self.timing(out), counts)
        return counts

    @staticmethod
    def timing(out):
        row, = map(json.loads, (out / "timing.jsonl").read_text().splitlines())
        return tuple(map(row.get, ("library_check_count", "library_reuse_count", "library_replay_reuse_count")))

    def test_diff_without_the_first_variable(self):
        # One check before the search and one in the fresh process that replays the certificates.
        with ThreadPoolExecutor() as pool:
            for row in pool.map(lambda second: self.diff(f"off{second}", env=self.environment(False, second)),
                                (False, True)):
                self.assertEqual(row, (2, None, None))
        self.assertFalse((self.root / "cache").exists())

    def test_diff_reuses_and_replay_does_not(self):
        self.assertEqual(self.diff("first"), (2, None, None))
        entry, = (self.root / "cache").glob("*.json")
        with ThreadPoolExecutor() as pool:
            second = pool.submit(self.diff, "second")
            replay = pool.submit(self.gmir, "replay", "--evidence", self.root / "first", "--strict")
            # The replay of the certificates in `diff` is a check, also after a reuse.
            self.assertEqual(second.result(), (1, 1, None))
            answer = replay.result()
        self.assertEqual((answer["status"], answer["libraryChecks"]), ("ACCEPTED", 1))
        self.assertEqual(list((self.root / "cache").glob("*.json")), [entry])

    def test_both_variables(self):
        # This `lake` records each library check. It fails for a library check while the file `fail` exists.
        # The file is not an input of the key, so a stored success stays valid.
        tools, calls, fail = self.root / "tools", self.root / "calls", self.root / "fail"
        tools.mkdir()
        fake = tools / "lake"
        fake.write_text("\n".join([
            "#!/bin/sh", 'for x in "$@"; do', '  if [ "$x" = leanchecker ]; then', f'    echo "$@" >> "{calls}"',
            f'    if [ -e "{fail}" ]; then echo "wrong declaration" >&2; exit 1; fi', "  fi", "done",
            f'exec "{shutil.which("lake")}" "$@"', ""]))
        fake.chmod(0o755)
        both = self.environment(second=True, PATH=f"{tools}:{os.environ['PATH']}")
        ran = lambda: len(calls.read_text().splitlines())  # noqa: E731
        # The check before the search is real. The replay uses it, and the evidence says so.
        self.assertEqual(self.diff("cold", env=both), (1, 1, 1))
        self.assertEqual(ran(), 1)
        fail.touch()
        self.assertEqual(self.diff("warm", env=both), (0, 2, 1))
        example = ROOT / "examples/add-zero.mir"
        row = self.gmir("prove", example, "--equiv", "--certificate", self.root / "equiv.gmir", env=both)
        self.assertEqual((row["status"], row["libraryCheck"]), ("PROVED", "reused"))
        self.assertEqual(ran(), 1)
        # Each of these commands runs the check itself, so each one sees the failure.
        strict = [("replay", "--evidence", self.root / "warm", "--strict"),
                  ("replay", self.root / "equiv.gmir", "--rewrite", example),
                  ("verify", example, "--output", self.root / "failed"), ("prove", example)]
        with ThreadPoolExecutor() as pool:
            for args, err in zip(strict, pool.map(lambda args: self.gmir(*args, env=both, code=1), strict)):
                with self.subTest(args[0]):
                    self.assertIn("the kernel recheck returned 1: wrong declaration", err)
        audit = subprocess.run([sys.executable, "-B", "-S", "integration/logic_audit.py", "--check"], cwd=ROOT,
                               env=both, capture_output=True, text=True)
        self.assertNotEqual(audit.returncode, 0)
        self.assertIn("wrong declaration", audit.stderr)
        self.assertEqual(ran(), 6)
        # Evidence of a run with a reuse is not a problem for strict replay. It makes its own check.
        fail.unlink()
        answer = self.gmir("replay", "--evidence", self.root / "warm", "--strict", env=both)
        self.assertEqual((answer["status"], answer["libraryChecks"], ran()), ("ACCEPTED", 1, 7))

    def test_verify_does_not_use_the_cache(self):
        self.gmir("verify", ROOT / "examples/add-zero.mir", "--output", self.root / "verify",
                  env=self.environment(second=True))
        self.assertEqual(self.timing(self.root / "verify"), (2, None, None))
        self.assertFalse((self.root / "cache").exists())
        report, = json.loads((self.root / "verify/report.json").read_text())["results"]
        self.assertNotIn("libraryCheck", report)


if __name__ == "__main__":
    unittest.main()
