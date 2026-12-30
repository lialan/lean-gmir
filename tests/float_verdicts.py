"""The production and tampering helpers of the floating-point tests (Phase 2.9).

`run_legal` is the way of these tests to `gmir diff`. It checks the live-ins of each function, and the MachineVerifier of llc must accept
the text.

A class has `cases`, a table with the form of `float_cases.CASES`. These classes have no test of their own.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

import native_report
import region_float
import region_fixtures as fx
import region_program
import region_replay
from float_cases import declared
from region_core.canon import RegionError
from slots import each, slot
from test_choice_production import run_texts
from test_flags import AXIOMS, environment, gmir
from test_float_inventory import compiler, need
from test_region_replay import edit, reseal

PROVED, REFUTED = "PROVED", "REFUTED"
# The statement of each verdict. `Refuted` has an execution of the new program that no execution of the old program permits.
STATEMENTS = {PROVED: ("beforeP.Refines afterP",), REFUTED: ("beforeP.Refuted afterP", "¬beforeP.Refines afterP")}
# LLVM accepts no generic operation that reads an undefined register. The product refuses these pairs too. The test
# test_region_convert.Compiler.test_each_pair shows that the MachineVerifier rejects these two functions and no other one.
REJECTED = "undef_operand", "undef_add"


def graph_of(name, body):
    """The graph of the production path. Generation and strict replay both call `region_replay.project`."""
    return region_replay.project(fx.module({name: body}), name, "old")[2].doc


def model_of(name, case):
    """The program class of the claim about a pair."""
    return region_program.model({s: graph_of(name, case[1 + k]) for k, s in enumerate(("old", "new"))})


def run_lean(test, *paths, text=None):
    """The output of Lean for the files or for the text. An error is a failure of `test`."""
    with tempfile.TemporaryDirectory() as tmp, slot():
        if text is not None:
            paths = Path(tmp) / "Test.lean",
            paths[0].write_text(text)
        run = subprocess.run(["lake", "env", "lean", *map(str, paths)], cwd=fx.ROOT, capture_output=True, text=True)
    test.assertEqual(run.returncode, 0, (run.stdout + run.stderr)[:3000])
    return run.stdout


def modules(cases):
    """The two texts of some pairs. The AMDGPU legalizer replaces some operations, for example the `bf16` conversions, so the
    snapshots come from before it, as in the historical pair."""
    return [declared(fx.module({n: c[side] for n, c in cases.items()}, legalized=False)) for side in (1, 2)]


def rejected(text):
    """The error of the MachineVerifier of the capture compiler, or None. llc stops at the first function that it rejects and names it."""
    argv = [str(need(compiler(), "the compiler of docs/phase29/captures.json (GMIR_TEST_FLOAT_LLC)")), "-mtriple=amdgcn-amd-amdhsa",
            "-mcpu=gfx1250", "-run-pass=none", "-verify-machineinstrs", "-x", "mir", "-o", os.devnull, "-"]
    run = subprocess.run(argv, input=text, capture_output=True, text=True)
    return (run.stderr or f"exit code {run.returncode}")[:600] if run.returncode else None


def undeclared(text):
    """The functions that read a physical register without a live-in of the entry block, with the registers."""
    found = {}
    for part in text.split("---\nname:")[1:]:
        function, body = part.split("\nbody:")
        reads = set(re.findall(r"= COPY (\$\w+)", body))
        entry = set(", ".join(re.findall(r"^ +liveins: (.*)$", body, re.M)[:1]).split(", "))
        lost = {r for r in reads - entry if not all("$" + part in entry for part in r[1:].split("_"))}
        if lost:
            found[function.split()[0]] = sorted(lost)
    return found


def illegal(text):
    """Why a text is no test input, or None. Without the compiler of the pin only the live-ins are checked. A gate requires it."""
    lost = undeclared(text)
    if lost:
        return f"no live-in: {lost}"
    head, *parts = text.split("---\nname:")
    known = [p for p in parts if p.split()[0] not in REJECTED]
    if known and (compiler() or os.environ.get("GMIR_TEST_FLOAT_REQUIRED")):
        return rejected("---\nname:".join([head, *known]))
    return None


def run_legal(here, texts, group="other"):
    """`run_texts` for two texts that LLVM accepts."""
    for side, text in zip(("before", "after"), texts, strict=True):
        reason = illegal(text)
        if reason:
            raise AssertionError(f"{here.name}/{side}.mir is no legal MIR: {reason}")
    start = time.monotonic()
    rows, manifests = run_texts(here, texts)
    retain(here, manifests, group, time.monotonic() - start)
    return rows, manifests


def retain(here, manifests, group, seconds):
    """Keep the checked outputs of the final matrix after its temporary roots expire."""
    if root := os.environ.get("GMIR_PHASE29_EVIDENCE"):
        dest = Path(tempfile.mkdtemp(dir=root, prefix=group + "-"))
        shutil.copytree(here / "out", dest / "out")
        (dest / "seconds").write_text(str(seconds))
        (dest / "strict.json").write_text(json.dumps(manifests))


def evident(test, name, case, row, again, want):
    """The function verdict, its scope, its theorem, its axioms and the same verdict from strict replay."""
    test.assertEqual((row["status"], row["scope"], row["function"]["status"]), (want, "Function", want), row)
    test.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]), ("ACCEPTED", want, want))
    if want == REFUTED:
        test.assertEqual(row["function"]["inputs"], again["function"]["inputs"])
    test.assertEqual(row["function"]["axioms"], AXIOMS)
    test.assertIn(row["function"]["theorem"], STATEMENTS[want])


def unanswered(test, row, again):
    """Neither the report nor strict replay has a verdict about the function. Without a change there is no evidence."""
    answers = [row["status"], *((x.get("function") or {}).get("status") for x in (row, again or {}))]
    test.assertFalse({PROVED, REFUTED} & set(answers), (answers, row.get("reason")))
    test.assertEqual(again["claim"]["status"] if again else native_report.UNCHANGED, row["status"], row.get("reason"))


class Verdicts(native_report.Gaps):
    """`gmir diff` and strict replay of all cases, in `shards` runs at the same time."""
    shards = 2
    texts = staticmethod(modules)

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)

        def job(k):
            # Each replay checks the library, so few groups are faster than many.
            names = [n for n in cls.cases if n not in REJECTED]
            return run_legal(cls.root / str(k), cls.texts({n: cls.cases[n] for n in names[k::cls.shards]}), cls.__module__)
        found = each(job, range(cls.shards))
        cls.enterClassContext(slot())
        cls.rows = {n: row for rows, _ in found for n, row in rows.items()}
        cls.replays = {x["name"]: x for _, manifests in found for x in manifests}
        cls.without_gaps({n: c[3] for n, c in cls.cases.items()})

    def test_the_tool_refuses_an_illegal_pair(self):
        """No report and no verdict, because LLVM does not accept the file."""
        for name in set(self.cases).intersection(REJECTED):
            with self.subTest(name), tempfile.TemporaryDirectory() as tmp:
                here = Path(tmp)
                for side, text in zip(("before", "after"), self.texts({name: self.cases[name]}), strict=True):
                    (here / (side + ".mir")).write_text(text)
                run = gmir("diff", here / "before.mir", here / "after.mir", "--forward", "--output", here / "out", env=environment({}))
                self.assertEqual((run.returncode, run.stdout), (2, ""), run.stderr)
                self.assertIn("Bad machine code", run.stderr)
                self.assertFalse((here / "out/report.json").exists())

    @native_report.retired(native_report.DOCUMENTS)
    def evidence(self, name):
        path, = self.root.glob(f"*/out/evidence/*-{name}")
        return path

    def decided(self, want, *names):
        """The function verdict, its scope, its theorem, its axioms and the same verdict from strict replay."""
        for name in names:
            with self.subTest(name):
                self.assertEqual(self.cases[name][3], want)
                if name in self.gaps:
                    continue
                evident(self, name, self.cases[name], self.rows[name], self.replays[name], want)

    def refused(self, *names):
        for name in names:
            if name in REJECTED:
                continue        # test_the_tool_refuses_an_illegal_pair
            with self.subTest(name):
                row, again = self.rows[name], self.replays[name]
                self.assertNotIn(self.cases[name][3], (PROVED, REFUTED))
                if name in native_report.NOW_DECIDED:
                    evident(self, name, self.cases[name], row, again, native_report.NOW_DECIDED[name])
                    continue
                self.assertIn(row["status"], ("UNSUPPORTED", "UNKNOWN"))
                self.assertFalse(row["function"], row)
                self.assertTrue(row["reason"])
                unanswered(self, row, again)

    def of(self, case, want):
        found = [n for n, (ids, _, _, w) in self.cases.items() if case in ids and w == want]
        self.assertTrue(found, case)
        return found

    @native_report.retired(native_report.DOCUMENTS)
    def steps(self, name):
        doc = json.loads((self.evidence(name) / "composition.json").read_text())
        return [s.get("rule", s["kind"]) for b in doc["blocks"] for s in b["steps"]]


class Forged:
    texts = staticmethod(modules)

    @native_report.retired(native_report.DOCUMENTS)
    def forged(self, name, file, *changes, lean=()):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        run_legal(root / "0", self.texts({name: self.cases[name]}))
        out = root / "0/out"
        source, = out.glob(f"evidence/*-{name}")

        def attempt(change):
            copy = Path(tempfile.mkdtemp(dir=root)) / "out"
            shutil.copytree(out, copy)
            path = copy / source.relative_to(out)
            if change:
                edit(path, file, change)
            reseal(path)
            try:
                return region_replay.strict(path)["status"]
            except (RegionError, region_replay.proof.Rejected) as exc:
                return f"REJECTED: {exc}"
        results = each(attempt, (None, *changes))
        for change, result in zip((None, *changes), results, strict=True):
            with self.subTest(change.__name__ if change else "unchanged"):
                self.assertRegex(result, "^REJECTED: " if change else "^ACCEPTED$")
                self.assertNotRegex(result, "digest|stale|hash")
                self.assertEqual(bool(re.search(r"\berror: ", result)), change in lean, result)

    @staticmethod
    def step(doc, rule):
        return next(s for b in doc["blocks"] for s in b["steps"] if s.get("rule") == rule)
