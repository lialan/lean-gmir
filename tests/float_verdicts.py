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

import region_float
import region_fixtures as fx
import region_program
import region_replay
from float_cases import declared
from region_core.canon import RegionError
from slots import each, slot
from test_choice_production import run_texts
from test_flags import AXIOMS
from test_float_inventory import compiler, need
from test_region_replay import edit, reseal

PROVED, REFUTED = "PROVED", "REFUTED"
TOP = "GMIR.{0}.RefinesOn Composition.old Composition.new (GMIR.EntryContract.Holds Composition.inputs)"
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
    if model_of(name, case) is region_float.FPProgram:
        claim = "GMIR.FPProgram.RefutedOn Refutation.old Refutation.new (GMIR.EntryContract.Holds Refutation.inputs)" if want == REFUTED else TOP.format("FPProgram")
    else:
        claim = "¬ GMIR.Program.RefinesOn Refutation.old Refutation.new (GMIR.EntryContract.Holds Refutation.inputs)" if want == REFUTED else TOP.format("Program")
    test.assertEqual(row["function"]["theorem"], claim)


def unanswered(test, row, again):
    """Neither the report nor strict replay has a verdict about the function. Without a change there is no evidence."""
    answers = [row["status"], *((x.get("function") or {}).get("status") for x in (row, again or {}))]
    test.assertFalse({PROVED, REFUTED} & set(answers), (answers, row.get("reason")))
    test.assertEqual(again["claim"]["status"] if again else "NO_GMIR_CHANGE", row["status"], row.get("reason"))


class Verdicts:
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
            return run_legal(cls.root / str(k), cls.texts({n: cls.cases[n] for n in list(cls.cases)[k::cls.shards]}), cls.__module__)
        found = each(job, range(cls.shards))
        cls.enterClassContext(slot())
        cls.rows = {n: row for rows, _ in found for n, row in rows.items()}
        cls.replays = {x["evidence"].split("/")[-1].split("-", 1)[1]: x for _, manifests in found for x in manifests}

    def evidence(self, name):
        path, = self.root.glob(f"*/out/evidence/*-{name}")
        return path

    def decided(self, want, *names):
        """The function verdict, its scope, its theorem, its axioms and the same verdict from strict replay."""
        for name in names:
            with self.subTest(name):
                self.assertEqual(self.cases[name][3], want)
                evident(self, name, self.cases[name], self.rows[name], self.replays[name], want)

    def refused(self, *names):
        for name in names:
            with self.subTest(name):
                self.assertEqual((self.rows[name]["status"], self.replays[name]["claim"]["status"]), ("UNSUPPORTED",) * 2)
                # Strict replay does not read report.json, so the report has its own check.
                self.assertNotIn((self.rows[name]["function"] or {}).get("status"), (PROVED, REFUTED), self.rows[name])
                self.assertFalse(self.replays[name].get("function"))
                reason, want = self.rows[name]["reason"], self.cases[name][3]
                self.assertTrue(reason and reason.startswith(want or "nondeterministic-value: "), reason)
                if want is None:
                    self.assertEqual(self.replays[name]["reason"], reason)
                    if {"29C13.beyond", "29C14.beyond"}.intersection(self.cases[name][0]):
                        self.assertIn("no precision contract", reason)

    def of(self, case, want):
        found = [n for n, (ids, _, _, w) in self.cases.items() if case in ids and w == want]
        self.assertTrue(found, case)
        return found

    def steps(self, name):
        doc = json.loads((self.evidence(name) / "composition.json").read_text())
        return [s.get("rule", s["kind"]) for b in doc["blocks"] for s in b["steps"]]


class Forged:
    texts = staticmethod(modules)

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
