"""The instruction families: collection, declarations, and a new family without an edit of a central file.

`Production` copies the checkout, adds the family below as new files, and runs the unchanged commands. `Merge` adds a
family on each of two branches of a scratch repository. docs/families.md is the manual.
"""
import argparse
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

import region_fixtures as fx
import dependencies
import families
import production_requests
import region_graph
import verdict
import verdicts
from slots import held, slot
from test_region_report import environment

ROOT = fx.ROOT
HERE = "integration/families"
# The opcode does not exist in LLVM. `expand` gives its value with a subtraction, and the strategy proves a statement
# that the general tactics also see, so the test can tell which one ran.
EXAMPLE = '''"""The reversed difference: a family for tests/test_families.py."""
from family import Family, Operation, Strategy, node, same


def reverse(w, args, extra):
    return node("G_SUB", w, args[1], args[0])


def candidate(dag, layout):
    return not layout and dag["inputs"] == [32, 32] and {op for op, _, _ in dag["nodes"]} == {"G_SUB", "G_SHL", "G_ADD"}


def theorem(dag):
    return """
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl
  simp only [Expr.eval, Op.eval]
  cases e.read 32 0 <;> cases e.read 32 1 <;> simp [add, sub, strict, shift, Refines]
  all_goals bv_omega
"""


FAMILY = Family(
    name="example",
    operations=(Operation("G_EXAMPLE_RSUB", 2, same, None, lambda shape: lambda a, b: b - a, True, expand=reverse),),
    strategies=(Strategy("example", 5, candidate, theorem),),
    tests=("test_example",),
    document="docs/families/example.md",
    lemmas=("GMIR/Integer.lean",),
)
'''
RSUB = "%r = G_EXAMPLE_RSUB %x, %y"
# Name to (old, new, status).
PAIRS = {
    "same": (RSUB, "%r = G_SUB %y, %x", "PROVED"),
    "strategy": ("%a = G_EXAMPLE_RSUB %x, %y\n%r = G_ADD %a, %x\n%s = G_SHL %r, #1",
                 "%s = G_ADD %y, %y", "PROVED"),
    "kept": ("%a = G_EXAMPLE_RSUB %x, %y\n%b = G_AND %a, #255\n%r = G_AND %b, #15",
             "%a = G_EXAMPLE_RSUB %x, %y\n%r = G_AND %a, #15", "PROVED"),
    "wrong": (RSUB, "%r = G_SUB %x, %y", "REFUTED"),
}


def tracked():
    """The files of the checkout that Git tracks or would track."""
    run = subprocess.run(["git", "ls-files", "-z", "-co", "--exclude-standard"], cwd=ROOT, capture_output=True, check=True)
    return [n for n in run.stdout.decode().split("\0") if n and (ROOT / n).is_file()]


def link(source, target):
    """A second name for a file that nothing writes. Another file system needs a copy."""
    try:
        os.link(source, target)
    except OSError:
        shutil.copy2(source, target)


def checkout(target, built=False):
    """Copy the files of the checkout. `built` adds the compiled library, which no test here changes."""
    for name in tracked():
        (target / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / name, target / name)
    if built:
        shutil.copytree(ROOT / ".lake", target / ".lake", copy_function=link, symlinks=True)
    return target


def add_family(root, name="example", text=EXAMPLE):
    """The files of one new family. No other file changes."""
    (root / HERE / (name + ".py")).write_text(text.replace("example", name).replace("EXAMPLE", name.upper()))
    (root / "docs/families" / (name + ".md")).write_text(f"# {name}\n\n`G_{name.upper()}_RSUB` is the reversed difference.\n")
    (root / "tests" / f"test_{name}.py").write_text("import unittest\n\n\nclass T(unittest.TestCase):\n    def test_a(self):\n        pass\n")


def python(root, code, *args, **env):
    path = os.pathsep.join(str(root / p) for p in ("integration", "region-core/python"))
    return subprocess.run([sys.executable, "-B", "-S", "-c", code, *args], cwd=root, capture_output=True, text=True,
                          env={**environment({}), "PYTHONPATH": path, **env})


class Declarations(unittest.TestCase):
    def test_each_family_is_complete(self):
        """The files that a declaration names exist, and the document names each opcode."""
        self.assertEqual([f.name for f in families.FAMILIES], sorted(p.stem for p in (ROOT / HERE).glob("[a-z]*.py")))
        for f in families.FAMILIES:
            with self.subTest(f.name):
                for name in f.tests:
                    path = ROOT / (name if name.endswith(".lean") else f"tests/{name}.py")
                    self.assertTrue(path.is_file(), path)
                text = (ROOT / f.document).read_text()
                for x in (*f.operations, *f.choices):
                    self.assertRegex(text, rf"\b{x.name}\b")

    def test_the_library_has_each_lemma_file(self):
        """A lemma file without its line in GMIR.lean is not in the library, so no proof can use it."""
        seen, waiting = set(), ["GMIR"]
        while waiting:
            name = waiting.pop()
            path = ROOT / (name.replace(".", "/") + ".lean")
            if name not in seen and path.is_file():
                seen.add(name)
                waiting += re.findall(r"^(?:public )?import ([\w.]+)", path.read_text(), re.M)
        for f in families.FAMILIES:
            for name in f.lemmas:
                self.assertIn(name.removesuffix(".lean").replace("/", "."), seen, f.name)

    def test_an_operation_without_a_family_has_no_meaning(self):
        self.assertEqual(families.split("G_NO_FAMILY"), (None, ""))
        self.assertFalse(families.modeled("G_NO_FAMILY"))
        for key in ("G_ADD:1", "G_ICMP", "G_ICMP:foo", "COPY:0"):
            self.assertFalse(families.modeled(key), key)
        for key in ("G_SEXT_INREG:01", "G_EXTRACT:", "G_EXTRACT:-1"):
            self.assertFalse(families.exact(key), key)
        with self.assertRaises(region_graph.Unsupported):
            region_graph.check_operands("G_NO_FAMILY", ["i32"], ["i32"])

    def test_the_gates_run_the_tests_of_each_family(self):
        import matrix
        self.assertEqual(matrix.MODULES.keys() & {"test_example"}, set())
        with mock.patch.object(families, "tests", return_value=["test_example", "tests/RegionExample.lean"]):
            self.assertEqual(matrix.place("test_example"), (12, 1))
            self.assertIn("RegionExample", matrix.p0_lean())
        self.assertIn("families.tests()", (ROOT / "integration/check.sh").read_text())


class Collection(unittest.TestCase):
    """The collector on a copy of integration/families/ with a fault."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for part in ("integration", "region-core/python"):
            shutil.copytree(ROOT / part, self.root / part, ignore=shutil.ignore_patterns("__pycache__"))
        self.folder = self.root / HERE

    def collect(self, **env):
        return python(self.root, "import families; print(*(f.name for f in families.FAMILIES))", **env)

    def rejected(self, reason):
        run = self.collect()
        self.assertNotEqual(run.returncode, 0)
        self.assertRegex(run.stderr.strip().splitlines()[-1], "^family.Invalid: .*" + reason)

    def add(self, text, name="example"):
        (self.folder / (name + ".py")).write_text(text)

    def test_a_new_file_is_collected_in_sorted_order(self):
        self.add(EXAMPLE)
        run = self.collect()
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(run.stdout.split(), sorted([*(f.name for f in families.FAMILIES), "example"]))

    def test_a_duplicate_is_an_error(self):
        self.add(EXAMPLE)
        self.add(EXAMPLE.replace('name="example"', 'name="other"').replace('Strategy("example"', 'Strategy("other"'), "other")
        self.rejected("duplicate operation G_EXAMPLE_RSUB in the families example and other")
        self.add(EXAMPLE.replace('name="example"', 'name="other"').replace("EXAMPLE_RSUB", "OTHER"), "other")
        self.rejected("duplicate proof example in the families example and other")
        (self.folder / "other.py").unlink()
        for name in ("G_ADD", "G_FREEZE"):     # A deterministic operation and one with a choice.
            self.add(EXAMPLE.replace("G_EXAMPLE_RSUB", name))
            self.rejected(f"duplicate operation {name} ")

    def test_an_incomplete_family_is_an_error(self):
        operation = re.search(r'Operation\("G_EXAMPLE_RSUB".*?expand=reverse\)', EXAMPLE)[0]
        for old, new, reason in (
                (operation, 'Operation("G_EXAMPLE_RSUB", 0, same, None, lambda shape: None, True, expand=reverse)', "operands is missing"),
                (operation, 'Operation("G_EXAMPLE_RSUB", 2, None, None, lambda shape: None, True, expand=reverse)', "types is missing"),
                (operation, 'Operation("G_EXAMPLE_RSUB", 2, same, None, None, True, expand=reverse)', "run is missing"),
                (operation, 'Operation("G_EXAMPLE_RSUB", 2, same, None, lambda shape: None, None, expand=reverse)', "stable is missing"),
                (operation, 'Operation("G_EXAMPLE_RSUB", 2, same, None, lambda shape: None, True)', "exactly one of lean, expand and copy"),
                (operation, 'Operation("G_EXAMPLE_RSUB", 2, same, "", lambda shape: None, True)', "lean is missing"),
                (operation, "", "it declares no operation"),
                ('tests=("test_example",)', "tests=()", "tests is missing"),
                ('lemmas=("GMIR/Integer.lean",)', "lemmas=()", "lemmas is missing"),
                ('document="docs/families/example.md"', 'document=""', "document is missing"),
                ('name="example"', 'name="sample"', "the field name is 'sample'"),
                ('Strategy("example", 5', 'Strategy("example", 200', "order must be"),
                ('Strategy("example", 5', 'Strategy("semantics", 5', "proof name 'semantics'"),
                ("candidate, theorem),)", "candidate, None),)", "theorem is missing"),
                ("FAMILY = ", "OTHER = ", "no FAMILY")):
            with self.subTest(reason):
                self.assertEqual(EXAMPLE.count(old), 1)
                self.add(EXAMPLE.replace(old + "," if not new and old == operation else old, new))
                self.rejected(reason)
        # A field that Family or Operation needs is already an error of Python.
        for old in ('    document="docs/families/example.md",\n', '    tests=("test_example",),\n'):
            self.add(EXAMPLE.replace(old, ""))
            run = self.collect()
            self.assertNotEqual(run.returncode, 0)
            self.assertIn("missing 1 required positional argument", run.stderr)

    def test_an_unknown_entry_is_an_error(self):
        for name in ("Example.py", "example.txt", "example-1.py", ".example.py"):
            with self.subTest(name):
                (self.folder / name).write_text(EXAMPLE)
                self.rejected("unknown entry " + re.escape(name))
                (self.folder / name).unlink()
        (self.folder / "sub").mkdir()
        self.rejected("unknown entry sub")
        (self.folder / "sub").rmdir()
        outside = self.root / "example.py"
        outside.write_text(EXAMPLE)
        (self.folder / "example.py").symlink_to(outside)
        self.rejected("unknown entry example.py")
        (self.folder / "example.py").unlink()
        self.add("", "_shared")
        self.rejected("no family imports the helper _shared")
        self.add(EXAMPLE.replace("from family import", "from families import _shared  # noqa: F401\nfrom family import"))
        self.assertEqual(self.collect().returncode, 0)

    def test_no_setting_adds_a_family(self):
        """Code outside the directory is not read, also if it is first on the module path."""
        other = self.root / "other"
        (other / "families").mkdir(parents=True)
        (other / "families/__init__.py").write_text("raise SystemExit('outside code ran')\n")
        (other / "families/example.py").write_text(EXAMPLE)
        # The commands start Python with -E, so PYTHONPATH has no effect on them. See `gmir` in GMIR/Worker.lean.
        code = f"import sys; sys.path.insert(0, {str(self.root / 'integration')!r}); import families; print(len(families.FAMILIES))"
        run = subprocess.run([sys.executable, "-B", "-S", "-c", code], cwd=other, capture_output=True, text=True,
                             env={**os.environ, "PYTHONPATH": str(other), "GMIR_FAMILIES": str(other / "families")})
        self.assertEqual((run.returncode, run.stdout.strip()), (0, str(len(families.FAMILIES))), run.stderr)


class Identity(unittest.TestCase):
    """Each file of the directory is in the checker identity. A later, changed or removed one gives another identity."""

    def test_the_checker_identity_has_each_family(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / HERE).mkdir(parents=True)
            for path in (ROOT / HERE).glob("*.py"):
                shutil.copy(path, root / HERE)
            shutil.copy(ROOT / "integration/family.py", root / "integration")
            with mock.patch.object(dependencies, "ROOT", root):
                first = dependencies.checker_files()
                self.assertLessEqual({f"{HERE}/{f.name}.py" for f in families.FAMILIES}
                                     | {HERE + "/__init__.py", "integration/family.py"}, first.keys())
                (root / HERE / "example.py").write_text(EXAMPLE)
                second = dependencies.checker_files()
                self.assertEqual(second.keys() - first.keys(), {HERE + "/example.py"})
                with (root / HERE / "example.py").open("a") as out:
                    out.write("# changed\n")
                self.assertNotEqual(dependencies.checker_files(), second)
                (root / HERE / "example.py").unlink()
                self.assertEqual(dependencies.checker_files(), first)
                self.assertFalse(dependencies.digests(dependencies.SEARCH).keys() & first.keys())


@fx.real_library_check
class Production(unittest.TestCase):
    """The commands of a copy of the checkout with one more family. No central file is different."""

    @classmethod
    def setUpClass(cls):
        cls.enterClassContext(slot())  # The commands run one after the other, so the class is one job.
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.top = Path(cls.tmp.name)
        for k, name in enumerate(("before", "after")):
            (cls.top / (name + ".mir")).write_text(fx.module({n: fx.block(p[k], "%s" if n == "strategy" else "%r")
                                                              for n, p in PAIRS.items()}))
        cls.root = checkout(cls.top / "copy", built=True)
        cls.files = {n: (cls.root / n).read_bytes() for n in tracked() if (cls.root / n).is_file()}
        add_family(cls.root)
        cls.run_ = cls.gmir("diff", cls.top / "before.mir", cls.top / "after.mir", "--forward", "--output", cls.top / "out")
        cls.report = json.loads((cls.top / "out/report.json").read_text())["functions"]

    @classmethod
    def gmir(cls, *args, root=None):
        return subprocess.run([str((root or cls.root) / ".lake/build/bin/gmir"), *map(str, args)], capture_output=True,
                              text=True, env=environment({}), timeout=fx.COMMAND_LIMIT)

    def test_no_central_file_is_different(self):
        """The family is three new files, and the commands changed no file of the copy."""
        found = {str(p.relative_to(self.root)) for p in self.root.rglob("*") if p.is_file() and ".lake" not in p.parts
                 and "__pycache__" not in p.parts}
        self.assertEqual(found - self.files.keys(), {HERE + "/example.py", "docs/families/example.md", "tests/test_example.py"})
        for name, data in self.files.items():
            self.assertEqual((self.root / name).read_bytes(), data, name)

    def test_the_family_is_checked_executed_and_proved(self):
        for name, (_, _, status) in PAIRS.items():
            row = self.report[name]
            with self.subTest(name):
                self.assertEqual((row["status"], row["basis"]),
                                 (status, "function-theorem" if status == "PROVED" else "function-refutation"), row)
        # The executor found the state of the refutation, and Lean checked it.
        self.assertEqual(self.report["wrong"]["function"]["ends"], dict(old="returns", new="returns"))

    def test_the_strategy_of_the_family_proves_its_statement(self):
        found = set()
        for path in (self.top / "out").rglob("*"):
            if path.is_file() and path.suffix not in (".mir", ".lean"):
                try:
                    body = json.loads(path.read_text())["body"]
                except (ValueError, KeyError, TypeError, UnicodeDecodeError):
                    continue
                found |= set(body.get("proof", {}))
        self.assertIn("example", found)

    def test_an_invalid_instruction_is_rejected(self):
        code = ("import sys; from region_graph import check_operands\n"
                "try: check_operands('G_EXAMPLE_RSUB', ['i32'], sys.argv[1:])\n"
                "except ValueError as e: print(type(e).__name__, e)\nelse: print('accepted')")
        for types, answer in ((("i32", "i32"), "^accepted"), (("i32",), "^Invalid .*needs 2 operands"),
                              (("i32", "i16"), "^Invalid .*operand types")):
            run = python(self.root, code, *types)
            self.assertRegex(run.stdout, answer, run.stderr)

    def test_strict_replay_and_the_identity(self):
        def replay(root=None):
            run = self.gmir("replay", "--evidence", self.top / "out", "--strict", root=root)
            return run.returncode, run.stdout + run.stderr
        code, text = replay()
        self.assertEqual(code, 0, text)
        self.assertEqual(json.loads(text)["status"], "ACCEPTED")
        # Without the family, with a changed one, or with one more, the evidence is stale.
        path = self.root / HERE / "example.py"
        more = self.root / HERE / "later.py"
        try:
            for change in (lambda: path.write_text(EXAMPLE + "# changed\n"), path.unlink,
                           lambda: (path.write_text(EXAMPLE), more.write_text(
                               EXAMPLE.replace("example", "later").replace("EXAMPLE", "LATER")))):
                change()
                rejected, detail = replay()
                self.assertNotEqual(rejected, 0)
                self.assertIn("checkerDeps", detail)
        finally:
            more.unlink(missing_ok=True)
            path.write_text(EXAMPLE)
        self.assertIn("checkerDeps", replay(ROOT)[1])

    def test_the_operation_is_unsupported_without_the_family(self):
        out = self.top / "plain"
        self.gmir("diff", self.top / "before.mir", self.top / "after.mir", "--forward", "--output", out, root=ROOT)
        rows = json.loads((out / "report.json").read_text())["functions"]
        for name, row in rows.items():
            with self.subTest(name):
                self.assertEqual(row["status"], "UNSUPPORTED", row)


class Records(unittest.TestCase):
    """tests/verdicts.py finds each change of an answer, and it accepts only new hashes of files."""

    def record(self, **changes):
        region, digest = changes.pop("region", "0123456789abcdef"), changes.pop("digest", "a" * 64)
        x = dict(status="PROVED", reason=f"region {region}", theorem="T", program="p", text="t", graph="g", proof="c",
                 name="f", output=0) | changes
        claim = dict(theorem=x["theorem"], programs=dict(old=x["program"]), graphs=dict(old=digest))
        row = dict(status=x["status"], reason=x["reason"], semanticKey=digest,
                   regions=[dict(id=region, counterexample=dict(output=x["output"]))])
        return dict(case=dict(code=0, answer=dict(functions={x["name"]: row}, certificates=dict(r=x["proof"]), evidence={"base.x:f:0": {
            "function.json": claim, "graph.old.json": x["graph"], "statements": [dict(status="PROVED", text=x["text"])]}})))

    def compare(self, old, new):
        with tempfile.TemporaryDirectory() as tmp:
            top = Path(tmp)
            for name, rows in (("old", old), ("new", new)):
                (top / name).mkdir()
                (top / name / "verdicts.json").write_text(json.dumps(rows))
            run = subprocess.run([sys.executable, "-B", "-S", str(ROOT / "tests/verdicts.py"), "compare", str(top / "old"),
                                  str(top / "new"), "--identities", str(top / "list")], capture_output=True, text=True)
            return run.returncode, run.stdout, (top / "list").read_text()

    def test_only_hashes_can_differ(self):
        code, text, fields = self.compare(self.record(), self.record(region="fedcba9876543210", digest="b" * 64))
        self.assertEqual(code, 0, text)
        self.assertEqual([x.split("\t")[0] for x in fields.splitlines()], [
            "evidence.*.function.json.graphs.old", "functions.*.regions.id, also in a reason", "functions.*.semanticKey"])

    def test_each_other_change_is_a_difference(self):
        for change in (dict(status="UNKNOWN"), dict(reason="other"), dict(theorem="U"), dict(program="q"), dict(text="u"),
                       dict(graph="h"), dict(proof="d"), dict(reason="region fedcba9876543210"), dict(output=1)):
            with self.subTest(change):
                code, text, _ = self.compare(self.record(), self.record(**change))
                self.assertEqual((code, "differences: 1" in text), (1, True), text)

    def test_a_function_with_the_name_of_a_field_hides_nothing(self):
        """The lists of `compare` name exact paths."""
        for name in ("stats", "certificate", "output", "semanticKey", "forward", "graphs", "timing"):
            with self.subTest(name):
                code, text, _ = self.compare(self.record(name=name), self.record(name=name, status="UNKNOWN"))
                self.assertEqual((code, "differences: 1" in text), (1, True), text)

    def test_both_directions_of_an_answer_are_compared(self):
        def both(**change):
            rows = self.record(region="0" * 16 if change.pop("other", 0) else "1" * 16)
            row = rows["case"]["answer"]["functions"].pop("f")
            rows["case"]["answer"]["functions"]["f"] = dict(status="PROVED", forward=row, reverse={**row, **change})
            return rows
        self.assertEqual(self.compare(both(), both(other=1, semanticKey="b" * 64))[0], 0)
        self.assertEqual(self.compare(both(), both(status="REFUTED"))[0], 1)

    def test_a_record_without_claims_is_not_a_pass(self):
        rows = self.record()
        rows["case"]["answer"]["evidence"] = {}
        self.assertEqual(self.compare(rows, rows)[0], 1)

    def test_a_command_in_one_record_only_is_a_difference(self):
        one = self.record()
        both = one | dict(other=one["case"])
        for old, new in ((one, both), (both, one)):
            code, text, _ = self.compare(old, new)
            self.assertEqual((code, "differences: 1" in text), (1, True), text)

    def test_the_reader_hides_only_the_output_path_and_the_file_hashes(self):
        def answer(folder, kind, dump="body", files="a", theorem="T"):
            """`gmir pass` writes a dump that names its output directory. `gmir prove` prints a certificate."""
            where, out = folder, folder / "out"
            out.mkdir(parents=True)
            text = f"; ModuleID = '{out}/test-0.mir'\n{dump}\n"
            digest = hashlib.sha256(text.encode()).hexdigest()
            if kind == "pass":
                (out / "0-base.mir").write_text(text)
                (out / "report.json").write_text(json.dumps(dict(output=str(out), runs=[dict(
                    base=dict(sha256=digest), functions=dict(f=dict(status="PROVED")))])))
            printed = dict(status="PROVED", certificate=dict(sha256=files, body=dict(
                theorem=theorem, dependencies=dict(lean="1", files={files: "0", **({"new": "1"} if files == "b" else {})}))))
            done = subprocess.CompletedProcess([], 0, json.dumps(printed), "")
            found = verdicts.answered(kind, done, where, [(out, "OUTPUT")])
            return dict(verdicts.leaves(found, ("answer",)))

        def different(kind, **change):
            with tempfile.TemporaryDirectory() as tmp:
                a, b = answer(Path(tmp) / "a", kind), answer(Path(tmp) / "b", kind, **change)
            return {verdicts.field(k) for k in a.keys() | b.keys() if a.get(k) != b.get(k)}
        self.assertEqual(different("pass"), set())
        self.assertEqual(different("pass", dump="other"), {"report.runs.base.sha256"})
        self.assertNotIn("report.runs.base.sha256", verdicts.IDENTITY | verdicts.VOLATILE)
        hashes = {"certificate.body.dependencies.files", "certificate.sha256"}
        self.assertEqual(different("prove", files="b"), hashes)
        self.assertLessEqual(hashes, verdicts.IDENTITY)
        self.assertEqual(different("prove", theorem="U"), {"certificate.body.theorem"})

    def rewrites(self, folder, *rows):
        """An output of `gmir verify --equiv` without a real proof: (forward, reverse) for each input. Also its replay."""
        out, results, index, checked, texts = folder / "out", [], [], [], []
        root = f"/old/{folder.name}/out"
        for k, (forward, reverse) in enumerate(rows):
            text = f"rewrite {k}\n".encode()
            name = hashlib.sha256(text).hexdigest()
            here = out / f"evidence/{k:04d}-region"
            here.mkdir(parents=True)
            (out / f"{name}.mir").write_bytes(text)
            both = dict(forward=dict(direction="forward", status=forward), reverse=dict(direction="reverse", status=reverse))
            same = dict(comparison="target_refines_source", direction="new_refines_old", status=verdict.equivalence(**both), basis=None,
                        conclusion="equivalence", semanticKey=name, reason=None)
            row = dict(same, file=f"in/{k}.mir", rewrite=name + ".mir", **both)
            if {"PROVED", "REFUTED"} & {forward, reverse}:
                body = dict(rewrite=text.decode(), status=same["status"], **both)
                raw = json.dumps(dict(body=body, sha256=verdicts.digest(body))).encode()
                (out / f"{name}.gmir").write_bytes(raw)
                same["basis"] = "region-certificate"
                row.update(basis=same["basis"], certificate=name + ".gmir", certificateSHA256=verdicts.sha(raw), replay="ACCEPTED")
            results.append(row)
            claim = dict(same, path=f"evidence/{here.name}", function=f"{k}.mir", input=f"in/{k}.mir", occurrence=0)
            manifest = dict(schema="RegionStatement/v1", claim=claim, rewrite=name + ".mir", certificate=row.get("certificate"),
                            certificateHash=row.get("certificateSHA256"), checkerDeps="deps")
            (here / "manifest.json").write_text(json.dumps(manifest))
            index.append(dict(claim, sha256=verdicts.digest(manifest)))
            checked.append(dict(evidence=f"{root}/evidence/{here.name}", status="ACCEPTED" if row.get("certificate") else "NO_EVIDENCE",
                                claim={k: same[k] for k in ("status", "basis", "conclusion")}))
            texts.append(text)
        (out / "run.json").write_text(json.dumps(dict(manifests=index)))
        totals = verdict.summary(results, "supplied rewrites")
        report = dict(status=totals["verdict"], results=results, summary=totals)
        (out / "report.json").write_text(json.dumps(report))
        (folder / "stdout").write_text(json.dumps(dict(output=root, **report)))
        return report, dict(status="ACCEPTED", manifests=checked, checkerDeps="deps", summary=verdict.summary(index, "indexed claims")), texts

    @contextlib.contextmanager
    def edited(self, path, change):
        """The document in a file with a change."""
        old = path.read_text()
        doc = json.loads(old)
        change(doc)
        self.assertNotEqual(doc, json.loads(old))
        path.write_text(json.dumps(doc))
        try:
            yield
        finally:
            path.write_text(old)

    @fx.real_library_check
    def test_each_result_of_a_rewrite_needs_its_own_certificate(self):
        def done(answer, code=0):
            text = json.dumps(answer)
            return subprocess.CompletedProcess([], code, "" if code else text, text if code else "")
        with tempfile.TemporaryDirectory() as tmp:
            top = Path(tmp)
            answer, replay, texts = self.rewrites(top, ("PROVED", "PROVED"), ("PROVED", "REFUTED"), ("PROVED", "UNKNOWN"))

            def faults(change=lambda answer, replay: None, **kw):
                a, r = json.loads(json.dumps([answer, replay]))
                change(a, r)
                return verdicts.faults("verify", top, a, kw.get("replay", done(r)), kw.get("texts", texts))
            self.assertEqual(faults(), [])

            def other(r, old, new):
                for x in r["manifests"]:
                    self.assertIn(old, x["evidence"])
                    x["evidence"] = x["evidence"].replace(old, new)
            for change in (lambda a, r: a["results"][0].update(status="REFUTED"),
                           lambda a, r: a["results"][2].update(status="PROVED"),
                           lambda a, r: a["results"][2]["reverse"].update(status="PROVED"),
                           lambda a, r: a["results"][1]["reverse"].update(status="PROVED"),
                           lambda a, r: a["results"][1].update(forward=a["results"][1]["reverse"], reverse=a["results"][1]["forward"]),
                           lambda a, r: a["results"][0].update(forward=a["results"][0]["reverse"], reverse=a["results"][0]["forward"]),
                           lambda a, r: a["results"].reverse(),
                           lambda a, r: a["results"].append(a["results"][0]),
                           lambda a, r: a["results"].pop(),
                           lambda a, r: a["results"][0].pop("certificate"),
                           lambda a, r: a["results"][0].update(certificateSHA256=a["results"][1]["certificateSHA256"]),
                           lambda a, r: r["manifests"].pop(),
                           lambda a, r: r["manifests"].reverse(),
                           lambda a, r: r["manifests"][0].update(status="NO_EVIDENCE"),
                           lambda a, r: r["manifests"][0]["claim"].update(status="REFUTED"),
                           # The replay of another request: the names below `out` are the same.
                           lambda a, r: other(r, top.name, "another"),
                           lambda a, r: other(r, "/old/", "/new/"),
                           lambda a, r: r.update(checkerDeps="other"),
                           lambda a, r: r["summary"].update(proven=3),
                           lambda a, r: r.update(status="OTHER")):
                self.assertTrue(faults(change))
            # The output has each answer in stdout and in report.json. A change of one of them only is a fault.
            for path in (top / "stdout", top / "out/report.json"):
                for change in (lambda d: d["results"][2].update(status="PROVED"), lambda d: d.update(status="PROVED"),
                               lambda d: d["summary"].update(verdict="PROVED"), lambda d: d["results"].pop()):
                    with self.subTest(path.name), self.edited(path, change):
                        self.assertTrue(faults())
            nothing = done(dict(reason=f"no region evidence below /old/{top.name}/out"), 1)
            self.assertTrue(faults(replay=nothing))
            self.assertTrue(faults(replay=None))
            self.assertTrue(faults(texts=texts[::-1]))
        # A result without a claim needs no evidence. A rejection for another reason, or of another output, is a failure.
        with tempfile.TemporaryDirectory() as tmp:
            top = Path(tmp)
            answer, _, texts = self.rewrites(top, ("UNKNOWN", "UNKNOWN"), ("UNSUPPORTED", "UNKNOWN"))
            for reason, accepted in ((f"no region evidence below /old/{top.name}/out", True), ("no region evidence below /old/another/out", False),
                                     ("checkerDeps", False)):
                self.assertEqual(verdicts.faults("verify", top, answer, done(dict(reason=reason), 1), texts) == [], accepted, reason)
            # No `.gmir` file, and a claim in one copy of the answer only.
            for path in (top / "stdout", top / "out/report.json"):
                with self.edited(path, lambda d: d["results"][0].update(status="PROVED")):
                    self.assertTrue(verdicts.faults("verify", top, answer, done(dict(reason=f"no region evidence below /old/{top.name}/out"), 1), texts))
        for lost in ("certificate", "rewrite", "manifest"):
            with self.subTest(lost), tempfile.TemporaryDirectory() as tmp:
                top = Path(tmp)
                answer, replay, texts = self.rewrites(top, ("PROVED", "PROVED"), ("REFUTED", "REFUTED"))
                self.assertEqual(verdicts.faults("verify", top, answer, done(replay), texts), [])
                name = answer["results"][1].get(lost)
                (top / "out" / name if name else top / "out/evidence/0001-region/manifest.json").unlink()
                found = verdicts.faults("verify", top, answer, done(replay), texts)
                self.assertTrue(found and all(x.startswith("1.mir: ") for x in found), found)

    def test_each_result_of_a_rewrite_is_one_answer(self):
        with tempfile.TemporaryDirectory() as tmp:
            answer, _, _ = self.rewrites(Path(tmp) / "one", ("PROVED", "PROVED"), ("PROVED", "REFUTED"))
        one = dict(status="PROVED", results=[dict(status="PROVED"), dict(status="UNKNOWN")])
        found = verdicts.verdicts(dict(both=dict(answer=answer), one=dict(answer=one), text=dict(answer="text")))
        self.assertEqual([x for x, _ in found.values()], ["PROVED", "PROVED", "PROVED", "REFUTED", "PROVED", "UNKNOWN", None])

    @fx.real_library_check
    def test_the_text_of_an_input_is_no_claim(self):
        """The file of a debug location, a function or a comment can have the name PROVED."""
        text = dict(functions=dict(PROVED=dict(name="PROVED", body=[dict(text="PROVED", sourceLocations=[dict(file="PROVED", line=12)])])))
        self.assertEqual(verdicts.stated(text), [])
        self.assertEqual(verdicts.faults("analyze", Path("none"), dict(text, status="ANALYZED"), None), [])
        for name in ("status", "newStatus", "finalVerdict"):
            text["functions"]["PROVED"]["body"][0][name] = "PROVED"
            self.assertEqual(verdicts.stated(text), [("functions", "PROVED", "body", 0, name)])
            self.assertTrue(verdicts.faults("analyze", Path("none"), text, None))
            del text["functions"]["PROVED"]["body"][0][name]
        self.assertEqual(verdicts.stated(["PROVED"]), [(0,)])

    @fx.real_library_check
    def test_the_mode_of_a_pull_request(self):
        """`--reverse-diagnostics` keeps the forward claim and a certificate for both directions, and each has evidence."""
        with tempfile.TemporaryDirectory() as tmp:
            top = Path(tmp)
            (top / "in").mkdir()
            for name in ("add-zero", "drop-nuw"):
                shutil.copy(ROOT / f"examples/{name}.mir", top / "in" / f"{name}.mir")
            (top / "in/jobs.json").write_text(json.dumps(dict(
                one=dict(command=["verify", "{in}/add-zero.mir", "{in}/drop-nuw.mir", verdicts.REVERSE]))))
            run = subprocess.run([sys.executable, "-B", "-S", str(ROOT / "tests/verdicts.py"), "record", str(ROOT), str(top / "in"),
                                  str(top / "out"), "--replay"], capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            rows = json.loads((top / "out/verdicts.json").read_text())["one"]["answer"]["results"]
            self.assertEqual([(x["status"], x["forward"]["status"], x["reverse"]["status"], x["conclusion"]) for x in rows],
                             [("PROVED", "PROVED", "PROVED", "rewrite_refinement"), ("PROVED", "PROVED", "REFUTED", "rewrite_refinement")])
            path = top / "out/one/out/report.json"
            doc = json.loads(path.read_text())
            doc["results"][1]["status"] = "REFUTED"
            path.write_text(json.dumps(doc))
            read = subprocess.run([sys.executable, "-B", "-S", str(ROOT / "tests/verdicts.py"), "read", str(top / "in"), str(top / "out"),
                                   str(top / "again"), "--replay"], capture_output=True, text=True)
            self.assertEqual(read.returncode, 1, read.stdout + read.stderr)

    def test_a_record_has_the_answers_of_both_commands(self):
        """`gmir diff` and `gmir verify` write a report.json with different content."""
        stub = ("#!{}\nimport json, pathlib, sys\nout = pathlib.Path(sys.argv[sys.argv.index('--output') + 1])\n"
                "out.mkdir()\ndoc = dict(functions={{}}) if sys.argv[1] == 'diff' else dict(status='PROVED', results=[])\n"
                "(out / 'report.json').write_text(json.dumps(doc))\nprint(json.dumps(doc))\n")
        with tempfile.TemporaryDirectory() as tmp:
            top = Path(tmp)
            path = top / "checkout/.lake/build/bin/gmir"
            path.parent.mkdir(parents=True)
            path.write_text(stub.format(sys.executable))
            path.chmod(0o755)
            (top / "in").mkdir()
            (top / "in/jobs.json").write_text(json.dumps(dict(a=dict(command=["diff", "a.mir", "b.mir"]),
                                                              b=dict(command=["verify", "c.mir"]))))
            run = subprocess.run([sys.executable, "-B", "-S", str(ROOT / "tests/verdicts.py"), "record", str(top / "checkout"),
                                  str(top / "in"), str(top / "out")], capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            rows = json.loads((top / "out/verdicts.json").read_text())
        self.assertEqual(rows["a"]["answer"]["functions"], {})
        self.assertEqual((rows["b"]["answer"]["status"], rows["b"]["answer"]["results"]), ("PROVED", []))

    @fx.real_library_check
    def test_strict_replay_of_each_output_is_checked(self):
        """The real commands. A claim of one function or of one rewrite cannot use the evidence of another one."""
        pair = ("%r = G_ADD %x, %y", "%r = G_ADD %y, %x")
        local = "inputs %x:_(i32), %y:_(i32)\n%r:_(i32) = G_SUB %x, %y\nret %r\n=>\n%r:_(i32) = G_SUB %x, %y\nret %r\n"
        with tempfile.TemporaryDirectory() as tmp:
            top = Path(tmp)
            (top / "in").mkdir()
            # A function without an observable output is UNSUPPORTED, and it has no region evidence.
            files = {name: [f"{name}.{side}.mir" for side in ("before", "after")] for name in ("claim", "none", "local")}
            for k, text in enumerate(pair):
                empty = fx.block(text, "")
                (top / "in" / files["claim"][k]).write_text(fx.module({"f": fx.block(text, "%r"), "g": empty}))
                (top / "in" / files["none"][k]).write_text(fx.module({"f": empty}))
            for name, text in zip(files["local"], (local, local.replace("%x, %y\nret %r\n=>", "%y, %x\nret %r\n=>")), strict=True):
                (top / "in" / name).write_text(text)
            # `both` is right in one direction only. `saved` has the function of `none`, in a saved directory.
            flags = [fx.module({"f": fx.block(x, "%r")}) for x in (pair[0], "%r = nsw G_ADD %x, %y")]
            files["both"] = ["both.before.mir", "both.after.mir"]
            for name, text in zip(files["both"], flags, strict=True):
                (top / "in" / name).write_text(text)
            fx.offline(top / "in/saved", dict(base={k: (top / "in" / x).read_text() for k, x in zip(("before", "after"), files["none"])}))
            jobs = dict(claim=dict(command=["diff", *files["claim"], "--forward"]), none=dict(command=["diff", *files["none"], "--forward"]),
                        local=dict(command=["verify", *files["local"]]), both=dict(command=["diff", *files["both"]]),
                        saved=dict(command=["offline", "{in}/saved"]))
            (top / "in/jobs.json").write_text(json.dumps(jobs))
            # A group with one slot runs one command at a time. Without a slot, each command takes its own.
            run = subprocess.run([sys.executable, "-B", "-S", str(ROOT / "tests/verdicts.py"), "record", str(ROOT),
                                  str(top / "in"), str(top / "out"), "--jobs", "4" if held() is None else "1", "--replay"],
                                 capture_output=True, text=True, env=environment({}))
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            self.assertIn("replay failures: none", run.stdout)
            rows = json.loads((top / "out/verdicts.json").read_text())
            self.assertEqual({n: x["status"] for n, x in rows["claim"]["answer"]["functions"].items()}, dict(f="PROVED", g="UNSUPPORTED"))
            self.assertEqual([x["status"] for x in rows["local"]["answer"]["results"]], ["PROVED", "REFUTED"])

            def faults(name, change=lambda answer: None, where=None, replay=None):
                answer = json.loads(json.dumps(rows[name]["answer"]))
                change(answer)
                return verdicts.faults(jobs[name]["command"][0], where or top / "out" / name, answer,
                                       replay or verdicts.finished(top / "out" / (name + ".replay")),
                                       verdicts.sources(jobs[name], top / "in"))
            for name in jobs:
                self.assertEqual(faults(name), [])
            empty = verdicts.finished(top / "out/none.replay")
            self.assertEqual((empty.returncode, empty.stdout), (1, ""), empty.stderr)
            # Strict replay accepts the complete output, but `g` has a manifest without evidence.
            self.assertIn("NO_EVIDENCE", (top / "out/claim.replay/stdout").read_text())
            for name, change in (("claim", lambda a: a["functions"]["g"].update(status="PROVED")),
                                 ("claim", lambda a: a["functions"].update(g=a["functions"]["f"])),
                                 ("claim", lambda a: a["functions"]["f"].update(status="REFUTED")),
                                 ("claim", lambda a: a["functions"]["f"]["regions"][0].update(status="REGION_REFUTED")),
                                 ("none", lambda a: a["functions"]["f"].update(status="PROVED")),
                                 ("local", lambda a: a["results"][1].update(status="PROVED"))):
                self.assertTrue(faults(name, change), name)
            self.assertTrue(faults("claim", replay=empty))
            # The directions of one function, each with its own correct evidence, at the place of the other one.
            both = rows["both"]["answer"]["functions"]["f"]
            self.assertEqual([both[k]["status"] for k in ("forward", "reverse")], ["REFUTED", "PROVED"])
            swap = lambda row: row.update(forward=row["reverse"], reverse=row["forward"])
            self.assertTrue(faults("both", lambda a: swap(a["functions"]["f"])))
            with self.edited(top / "out/both/out/report.json", lambda d: swap(d["functions"]["f"])):
                changed = json.loads((top / "out/both/out/report.json").read_text())["functions"]
                self.assertTrue(faults("both", lambda a: a.update(functions=changed)))
            # Also with the same exchange in run.json: the snapshots of the evidence show the direction.
            def exchange(doc):
                a, b = doc["manifests"]
                for k in ("path", "sha256"):
                    a[k], b[k] = b[k], a[k]
            with self.edited(top / "out/both/out/run.json", exchange):
                self.assertTrue(faults("both"))
            # The replay of the same output at another place.
            replay = verdicts.finished(top / "out/local.replay")
            replay.stdout = replay.stdout.replace("/out/local/out/", "/out/other/out/")
            self.assertTrue(faults("local", replay=replay))
            # A claim in one copy of an answer only.
            self.assertEqual(rows["saved"]["answer"]["functions"]["base.after_refines_base.before:f"]["status"], "UNSUPPORTED")
            for name, file, change in (
                    ("saved", "out/report.json", lambda d: d["runs"][0]["functions"]["f"].update(status="PROVED")),
                    ("saved", "out/report.json", lambda d: d["runs"][1].update(status="PROVED")),
                    ("saved", "out/report.json", lambda d: d["functions"]["base.after_refines_base.before:f"].update(status="PROVED")),
                    ("saved", "out/report.json", lambda d: d["counts"].update(PROVED=1)),
                    ("claim", "out/report.json", lambda d: d["regionCounts"].update(REGION_PROVED=9)),
                    ("claim", "out/report.json", lambda d: d.update(note=dict(status="PROVED"))),
                    ("claim", "stdout", lambda d: d["counts"].update(PROVED=2)),
                    ("claim", "stdout", lambda d: d["summary"].update(verdict="PROVED")),
                    ("local", "out/report.json", lambda d: d["results"][1].update(status="PROVED"))):
                with self.subTest(name=name, file=file), self.edited(top / "out" / name / file, change):
                    self.assertTrue(faults(name))
            for name, pattern in (("claim", "function.json"), ("claim", "manifest.json"), ("claim", "*.gmir"), ("claim", "graph.old.json"),
                                  ("local", "*.gmir"), ("local", "manifest.json")):
                with self.subTest(name=name, lost=pattern):
                    copy = top / "copy" / name
                    shutil.copytree(top / "out" / name, copy)
                    found = sorted(copy.rglob(pattern) if name == "local" else copy.glob("out/evidence/*-f/" + pattern))
                    found[-1].unlink()
                    self.assertTrue(faults(name, where=copy))
                    shutil.rmtree(copy)
            manifests = list((top / "out/claim").rglob("manifest.json"))
            self.assertTrue(manifests)
            for path in manifests:
                path.write_text("{}")
            stale = subprocess.run([str(ROOT / ".lake/build/bin/gmir"), "replay", "--evidence", str(top / "out/claim/out"), "--strict"],
                                   capture_output=True, text=True, env=environment({}))
            self.assertNotEqual(stale.returncode, 0)
            for name in ("claim", "none", "saved"):
                self.assertTrue(faults(name, replay=stale), stale.stderr)


class Requests(unittest.TestCase):
    """tests/production_requests.py knows each test module that can reach the checker."""

    def check(self):
        run = subprocess.run([sys.executable, "-B", "-S", str(ROOT / "tests/production_requests.py"), "check"], cwd=ROOT,
                             capture_output=True, text=True, env={**os.environ, "PYTHONPATH": "tests:region-core/tests"})
        return run.returncode, run.stdout + run.stderr

    def test_each_module_and_each_case_table_is_in_one_list(self):
        code, text = self.check()
        self.assertEqual(code, 0, text)

    def test_a_missing_or_double_entry_is_an_error(self):
        args = argparse.Namespace(inputs=None)
        for change, reason in (
                (dict(COMPARED=[x for x in production_requests.COMPARED if x != "test_legalizer"]), "test_legalizer: it can reach"),
                (dict(COMPARED=[*production_requests.COMPARED, "test_worker"]), "test_worker: in both lists"),
                (dict(COMPARED=[*production_requests.COMPARED, "test_none"]), "test_none: no such module"),
                (dict(TOOLS=production_requests.TOOLS - {"support"}), "support: this case table is not compared")):
            with self.subTest(reason), mock.patch.multiple(production_requests, **change), \
                    contextlib.redirect_stdout(io.StringIO()) as out:
                self.assertTrue(production_requests.check(args))
                self.assertIn(reason, out.getvalue())
        with mock.patch.object(verdicts, "SOURCES", verdicts.SOURCES - {"refinement_cases"}), \
                contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertTrue(production_requests.check(args))
            self.assertIn("refinement_cases: this case table", out.getvalue())

    def test_the_tests_of_a_family_need_no_entry(self):
        with tempfile.TemporaryDirectory() as tmp:
            here = Path(tmp)
            (here / "test_example.py").write_text("import example_cases\nfrom test_regions import gmir\ngmir('diff')\n")
            (here / "example_cases.py").write_text("")
            with mock.patch.multiple(production_requests, HERE=here, FOLDERS=(here,)):
                self.assertEqual(production_requests.case_tables([]), {"example_cases"})
                with mock.patch.object(families, "tests", return_value=["test_example", "tests/RegionExample.lean"]):
                    self.assertIn("test_example", production_requests.compared())
                    self.assertEqual(production_requests.case_tables(["test_example"]), set())

    def test_a_request_keeps_its_attributes_target_and_mode(self):
        with tempfile.TemporaryDirectory() as tmp:
            top, keys = Path(tmp), []
            body = {"f": fx.block("%r = G_ADD %x, %y", "%r")}
            for k, (options, mode, header) in enumerate(((dict(), [], ""), (dict(legalized=True), [], ""), (dict(cpu="gfx900"), [], ""),
                                                         (dict(), ["--total"], ""), (dict(), [], "amdgpu_kernel "))):
                (top / str(k)).mkdir()
                for side in ("a.mir", "b.mir"):
                    text = fx.module(body, **options)
                    self.assertIn("define ", text)
                    (top / str(k) / side).write_text(text.replace("define ", "define " + header))
                keys.append(production_requests.pieces(top, dict(command=["diff", f"{k}/a.mir", f"{k}/b.mir", "--forward", *mode])))
            self.assertEqual([len(x) for x in keys], [1] * 5)
            self.assertEqual(len(set.union(*keys)), 5)

    @fx.real_library_check
    def test_each_way_into_the_checker_is_recorded(self):
        """A process, a wrapper of it, a changed checker, the direct calls and the functions of the fixtures."""
        module = '''import os, subprocess, sys, tempfile, unittest
from pathlib import Path
import region_fixtures as fx
import proof, regions
from verify import verify_batch
BIN = fx.ROOT / ".lake/build/bin/gmir"
SWAP = "inputs %x:_(i8), %y:_(i8)\\n%r:_(i8) = G_ADD %x, %y\\nret %r\\n=>\\n%r:_(i8) = G_ADD %y, %x\\nret %r\\n"
STOP = [sys.executable, "-c", "pass"]
class All(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (self.root / "a.mir").write_text(SWAP)
    def test_process(self):
        subprocess.run([BIN, "check", self.root / "a.mir"], capture_output=True)
    def test_wrapper(self):
        subprocess.run([*STOP, BIN, "check", self.root / "a.mir"], env=dict(os.environ, GMIR_CHUNK_CACHE="x"))
    def test_module(self):
        subprocess.run([*STOP, "integration/cli.py", "eval", self.root / "a.mir"])
    def test_changed(self):
        subprocess.run([*STOP, "import runpy; runpy.run_path('integration/cli.py')", self.root / "a.mir"])
    def test_replay(self):
        subprocess.run([*STOP, BIN, "replay", self.root / "a.mir"])
    def test_batch(self):
        verify_batch(self.root, [SWAP, SWAP.replace("ADD", "AND")], {}, equiv=True)
    def test_local(self):
        batch = regions.Batch(self.root, "verify", equiv=True)
        batch.local(SWAP.replace("ADD", "OR"), "f", "f", lambda row: None)
        batch.finish()
    def test_reverse(self):
        for text in ("SUB", "SHL"):
            batch = regions.Batch(self.root, "verify", reverse_diagnostics=True)
            batch.local(SWAP.replace("ADD", text), "f", "f", lambda row: None)
            batch.finish()
        verify_batch(self.root, [SWAP.replace("ADD", "MUL")], {}, reverse_diagnostics=True)
    def test_prove(self):
        proof.prove_batch([(SWAP.replace("ADD", "XOR"),)])
    def test_unseen(self):
        if not BIN:
            verify_batch(self.root, [], {})
'''
        code = """import json, pathlib, sys, unittest
import region_fixtures, proof, regions, verify
import production_requests as p
# No proof here: this test reads the requests only.
verify.verify_batch = lambda *a, **kw: []
proof.prove_batch = lambda *a, **kw: []
regions.Batch.finish = lambda batch: None
top = pathlib.Path(sys.argv[1])
p.FOLDERS = p.FOLDERS + (top,)
sys.path.insert(0, str(top))
r = p.Recorder(top / "requests")
r.folder.mkdir()
r.install()
done = unittest.TextTestRunner().run(unittest.defaultTestLoader.loadTestsFromName("test_paths_example"))
table = dict(m=dict(calls={k: sorted(v) for k, v in r.calls.items()}))
p.FOLDERS = (top,)
print(json.dumps(dict(ok=done.wasSuccessful(), jobs=sorted(r.jobs.values(), key=str), skipped=r.skipped,
                      unseen=p.unseen(["test_paths_example"], table))))
"""
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "test_paths_example.py").write_text(module)
            # A gate or a CI runner can set variables that are settings of a request. They are not of this example.
            outside = {k: v for k, v in os.environ.items() if not production_requests.setting(k)}
            run = subprocess.run([sys.executable, "-B", "-S", "-c", code, tmp], cwd=ROOT, capture_output=True, text=True,
                                 env={**outside, "PYTHONPATH": "tests:region-core/tests"})
            self.assertEqual(run.returncode, 0, run.stderr)
            found = json.loads(run.stdout.splitlines()[-1])
        self.assertTrue(found["ok"], run.stderr)
        self.assertEqual([(x["command"], x["env"]) for x in found["jobs"]], [
            (["check", "{in}/0/a.mir"], dict(GMIR_CHUNK_CACHE="{out}.chunks")), (["check", "{in}/0/a.mir"], {}),
            (["eval", "{in}/0/a.mir"], {}), (["verify", "{in}/0/0.mir", "--equiv"], {}),
            *[(["verify", "{in}/0/0.mir", verdicts.REVERSE], {})] * 3,
            (["verify", "{in}/0/0.mir", "{in}/1/1.mir", "--equiv"], {}), (["verify", "{in}/0/0.mir"], {})])
        self.assertEqual(sum(found["skipped"].values()), 2)
        self.assertEqual([x[:2] for x in found["unseen"]], [["test_paths_example", "All.test_unseen"]])


class Merge(unittest.TestCase):
    def test_two_branches_with_a_family_each_merge(self):
        """Also with a lemma file and its line in GMIR.lean, at the same place."""
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = checkout(Path(tmp.name) / "scratch")

        def git(*args):
            run = subprocess.run(["git", "-c", "user.name=test", "-c", "user.email=test@example.invalid", "-c",
                                  "commit.gpgsign=false", *args], cwd=root, capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            return run.stdout
        for args in (("init", "-q", "-b", "main"), ("add", "-A"), ("commit", "-q", "-m", "base")):
            git(*args)
        last = re.findall(r"^import GMIR\.\w+\n", (root / "GMIR.lean").read_text(), re.M)[-1]
        for name in ("first", "second"):
            git("checkout", "-q", "-b", name, "main")
            add_family(root, name)
            path = root / HERE / (name + ".py")
            path.write_text(path.read_text().replace("GMIR/Integer.lean", f"GMIR/{name.title()}.lean"))
            (root / f"GMIR/{name.title()}.lean").write_text("import GMIR.Rule\n")
            text = (root / "GMIR.lean").read_text()
            (root / "GMIR.lean").write_text(text.replace(last, last + f"import GMIR.{name.title()}\n"))
            git("add", "-A")
            git("commit", "-q", "-m", name)
        git("checkout", "-q", "main")
        for name in ("first", "second"):
            git("merge", "-q", "--no-edit", name)
        self.assertEqual(git("status", "--porcelain"), "")
        changed = git("diff", "--name-status", "first~1", "main").splitlines()
        self.assertEqual([x for x in changed if x.startswith("M")], ["M\tGMIR.lean"])
        text = (root / "GMIR.lean").read_text()
        for name in ("First", "Second"):
            self.assertEqual(text.count(f"import GMIR.{name}\n"), 1)
        run = python(root, "import families; print(*families.OPERATIONS)")
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertLessEqual({"G_FIRST_RSUB", "G_SECOND_RSUB"}, set(run.stdout.split()))


if __name__ == "__main__":
    unittest.main()
