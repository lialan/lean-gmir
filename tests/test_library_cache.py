"""The scan of the tests that must make a real library check (tests/library_isolation.py)."""
import ast
import functools
import re
import subprocess
import sys
import unittest

import region_fixtures as fx
import library_isolation

ROOT = fx.ROOT
# A copy of the environment when the module or the class is read. Isolation that starts later cannot change it.
COPY = re.compile(r"\*\*os\.environ\b|dict\(os\.environ\b|os\.environ\.copy\(")
# The only calls that a setUp can make if a decorator of the test method is the isolation.
SAFE = ("TemporaryDirectory", "addCleanup", "Path")


def named(node, name):
    """True if `node` is a call of, or a reference to, `name` or `<module>.name`."""
    node = node.func if isinstance(node, ast.Call) else node
    if "." in name:
        return (isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name)
                and f"{node.value.id}.{node.attr}" == name)
    return (node.attr if isinstance(node, ast.Attribute) else getattr(node, "id", None)) == name


@functools.cache
def imported_strict(module):
    """Module-level helpers that replay, including calls through gmir_cli.
    Stop at other test imports to avoid cycles between test modules.
    """
    tree = ast.parse((ROOT / "tests" / f"{module}.py").read_text())
    return strict_names(tree, test_imports=False) & {n.name for n in tree.body if isinstance(n, ast.FunctionDef)}


def strict_names(tree, test_imports=True):
    """The names of the functions of a module whose source matches library_isolation.CONTENT, or that call such
    a function (also indirectly). Include helpers imported from test modules or gmir_cli under their local names.
    The match is by name, so it can only find more functions."""
    def follow(module):
        return module == "gmir_cli" or test_imports and (module or "").startswith("test_")

    defs = {}
    for n in ast.walk(tree):
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)):
            defs.setdefault(n.name, []).append(n)
    marked = {k for k, v in defs.items() if any(library_isolation.CONTENT.search(ast.unparse(d)) for d in v)}
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            for alias in n.names:
                if follow(alias.name):
                    marked.update(f"{alias.asname or alias.name}.{name}" for name in imported_strict(alias.name))
        if isinstance(n, ast.ImportFrom) and follow(n.module):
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
            # A strict replay through shared helpers and aliases.
            "from gmir_cli import replay as again\ndef helper(): again(out)\n"
            "class A(unittest.TestCase):\n    def test_a(self): helper()\n": ["A.test_a"],
            "import gmir_cli as cli\nclass A(unittest.TestCase):\n    def test_a(self): cli.replay(out)\n": ["A.test_a"],
            "from gmir_cli import compared as compare\nclass A(unittest.TestCase):\n    @classmethod\n"
            "    def setUpClass(cls): compare(tmp, cases)\n    def test_a(self): pass\n": ["A.test_a"],
            "from gmir_cli import environment, replay\n"
            "class A(unittest.TestCase):\n    def test_a(self):\n        replay(out)\n": ["A.test_a"],
            "from gmir_cli import replay as again\nclass A(unittest.TestCase):\n    @classmethod\n"
            "    def setUpClass(cls):\n        again(out)\n    def test_a(self): pass\n": ["A.test_a"],
            "from gmir_cli import environment\n"
            "class A(unittest.TestCase):\n    def test_a(self):\n        environment({})\n": [],
            # `replay` of the worker is another function.
            "import gmir_cli as cli\nclass A(unittest.TestCase):\n    def test_a(self): worker.replay(out)\n": [],
            "from worker import replay\nclass A(unittest.TestCase):\n    def test_a(self):\n        replay(out)\n": [],
            # The imported function calls the shared replay wrapper.
            "from test_choice_production import run_texts as compare\nclass A(unittest.TestCase):\n"
            "    def test_a(self): compare(tmp, texts)\n": ["A.test_a"],
            "import test_choice_production as choices\nclass A(unittest.TestCase):\n"
            "    def test_a(self): choices.run_texts(tmp, texts)\n": ["A.test_a"],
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

    def test_each_listed_test_exists(self):
        """library_isolation.LISTED names no test that is gone."""
        found = library_isolation.LISTED
        self.assertEqual(sum(map(len, found.values())), 10)
        self.assertLessEqual({"test_binding", "test_export_and_kernel"}, set(found["test_cli"]))
        self.assertIn("test_directions_and_adapters", found["test_pipeline"])
        for module, names in found.items():
            text = (ROOT / "tests" / f"{module}.py").read_text()
            for name in names:
                with self.subTest(module=module, name=name):
                    self.assertRegex(text, rf"\n    def {name}\(self")


if __name__ == "__main__":
    unittest.main()
