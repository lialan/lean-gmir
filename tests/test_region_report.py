"""The basis of each row: report.json, run.json and strict replay agree.

Each output comes from a real `gmir diff --forward` run on straight-line
functions without S_ENDPGM, so the older whole-function path ("legacy") and
the function-level path both run. Strict replay checks each run. A forged
run.json must be rejected.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import region_fixtures as fx
from test_region_replay import edit
from test_regions import chain, gmir

RETURNS = "source_returns_implies_target_returns"
TOTAL = "total_on_admissible_inputs"
DECISIVE_BASES = ("function-theorem", "function-refutation", "legacy-rewrite")
NAMES = ("drop_nuw", "two_adjacent", "add_nuw", "two_consumers_wrong")
# GMIR_LEAN_SECONDS lowers the Lean budget of the function-level theorem (region_program.run_lean).
# distinct_32 needs about 2.4 s of Lean and changed_48 about 1.1 s, so 1 s stops at least distinct_32.
LIMIT_SECONDS = "1"
# Each run: (flags, environment additions, functions).
RUNS = {
    "default": ([], {}, NAMES),
    "total": (["--total"], {}, NAMES),
    "compiled": (["--compiled"], {}, NAMES),
    "limit": (["--total"], {"GMIR_LEAN_SECONDS": LIMIT_SECONDS}, ("distinct_32", "changed_48")),
}


def environment(extra):
    env = {k: v for k, v in os.environ.items()
           if k not in ("GMIR_CONCLUSION", "GMIR_TRANSPORT", "GMIR_LEAN_SECONDS", "GMIR_CHUNK_CACHE")}
    return {**env, **extra}


def sources():
    pairs = fx.pairs()
    pairs["distinct_32"] = chain(32, lambda k: 2 * k + 1)
    for old, new in pairs.values():
        assert not any("S_ENDPGM" in s for s in (*old, *new))
    return pairs


def replay(path):
    """Strict replay through the CLI. Return the exit code, the answer and stderr."""
    run = gmir("replay", "--evidence", path, "--strict", env=environment({}))
    return run.returncode, json.loads(run.stdout) if run.returncode == 0 else None, run.stderr


class Basis(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        root = cls.root = Path(cls.tmp.name)
        pairs = sources()

        def diff(mode):
            flags, extra, names = RUNS[mode]
            d = root / ("in-" + mode)
            d.mkdir()
            for k, which in enumerate(("before", "after")):
                (d / (which + ".mir")).write_text(fx.module({n: pairs[n][k] for n in names}))
            run = gmir("diff", d / "before.mir", d / "after.mir", "--forward", "--output", root / mode, *flags,
                       env=environment(extra))
            if run.returncode:
                raise AssertionError(f"{mode}: {run.stdout}{run.stderr}")
            return root / mode
        # The runs share nothing. Each one starts its own Lean processes.
        with ThreadPoolExecutor(len(RUNS)) as pool:
            cls.outputs = dict(zip(RUNS, pool.map(diff, RUNS)))
        cls.reports = {m: json.loads((p / "report.json").read_text()) for m, p in cls.outputs.items()}
        cls.runs = {m: {x["function"]: x for x in json.loads((p / "run.json").read_text())["manifests"]}
                    for m, p in cls.outputs.items()}
        # Each forged directory is a copy of one complete output with one edit of run.json.
        cls.forged = {}
        for name, (mode, function, change) in cls.forgeries().items():
            path = root / ("forged-" + name)
            shutil.copytree(cls.outputs[mode], path)

            def apply(doc, function=function, change=change):
                change(next(x for x in doc["manifests"] if x["function"] == function))
            before = (path / "run.json").read_bytes()
            edit(path, "run.json", apply)
            assert (path / "run.json").read_bytes() != before, name
            cls.forged[name] = path
        jobs = {**{"ok-" + m: p for m, p in cls.outputs.items()}, **cls.forged}
        with ThreadPoolExecutor(len(jobs)) as pool:
            cls.replays = dict(zip(jobs, pool.map(replay, jobs.values())))

    @classmethod
    def forgeries(cls):
        """Name to (output, function, change of its run.json entry)."""
        default = cls.reports["default"]["functions"]
        other = default["two_adjacent"]["legacy"]["certificate"]
        refuted = default["add_nuw"]["legacy"]["certificate"]
        own = cls.reports["total"]["functions"]["drop_nuw"]["legacy"]["certificate"]

        def legacy_on_total(x, conclusion=None):
            x.update(status="PROVED", basis="legacy-rewrite",
                     legacy=dict(status="PROVED", certificate=own, rewrite=own.replace(".gmir", ".mir")))
            if conclusion:
                x["conclusion"] = conclusion
        return {
            "status-total": ("total", "drop_nuw", lambda x: x.update(status="PROVED")),
            "status-compiled": ("compiled", "two_adjacent", lambda x: x.update(status="PROVED")),
            "theorem-default": ("default", "drop_nuw", lambda x: x.update(basis="function-theorem", legacy=None)),
            "theorem-total": ("total", "drop_nuw", lambda x: x.update(basis="function-theorem")),
            "theorem-total-proved": ("total", "drop_nuw", lambda x: x.update(basis="function-theorem",
                                                                               status="PROVED")),
            "conclusion-default": ("default", "two_adjacent", lambda x: x.update(conclusion=TOTAL)),
            "conclusion-total": ("total", "two_adjacent", lambda x: x.update(conclusion=RETURNS)),
            "conclusion-legacy": ("default", "drop_nuw", lambda x: x.update(conclusion=TOTAL)),
            "legacy-status": ("default", "drop_nuw", lambda x: x["legacy"].update(status="REFUTED")),
            "legacy-status-both": ("default", "drop_nuw", lambda x: (x.update(status="REFUTED"),
                                                                     x["legacy"].update(status="REFUTED"))),
            "legacy-certificate": ("default", "drop_nuw", lambda x: x["legacy"].update(certificate=other)),
            "legacy-certificate-refuted": ("default", "drop_nuw", lambda x: x["legacy"].update(certificate=refuted)),
            "legacy-pair": ("default", "drop_nuw", lambda x: x["legacy"].update(
                certificate=other, rewrite=other.replace(".gmir", ".mir"))),
            "legacy-on-total": ("total", "drop_nuw", legacy_on_total),
            "legacy-on-total-returns": ("total", "drop_nuw", lambda x: legacy_on_total(x, RETURNS)),
        }

    def entry(self, mode, function):
        """The report row, the run.json entry and the replayed manifest of one function."""
        code, answer, err = self.replays["ok-" + mode]
        self.assertEqual(code, 0, err)
        replayed, = [x for x in answer["manifests"] if x["evidence"].endswith("-" + function)]
        self.assertEqual(replayed["status"], "ACCEPTED")
        return self.reports[mode]["functions"][function], self.runs[mode][function], replayed

    def agree(self, mode, function, status, basis, conclusion):
        """The four views of one row agree. Return them."""
        row, run, replayed = self.entry(mode, function)
        self.assertEqual((row["status"], row["basis"], row["conclusion"]), (status, basis, conclusion), row)
        self.assertEqual((run["status"], run["basis"], run["conclusion"]), (status, basis, conclusion), run)
        self.assertEqual(replayed["claim"], dict(status=status, basis=basis, conclusion=conclusion))
        # The older path states the default conclusion only, in each mode.
        self.assertEqual(row["legacy"]["conclusion"], RETURNS)
        if basis == "legacy-rewrite":
            self.assertTrue(row["legacy"]["decides"])
            self.assertIsNone(row["legacy"]["withheld"])
            self.assertEqual(run["legacy"]["status"], row["legacy"]["status"])
            self.assertEqual(run["legacy"]["certificate"], row["legacy"]["certificate"])
            self.assertEqual((replayed["legacy"]["status"], replayed["legacy"]["replayed"]),
                             (row["legacy"]["status"], True))
        else:
            self.assertFalse(row["legacy"]["decides"])
            self.assertIsNone(run["legacy"])
            self.assertIsNone(replayed.get("legacy"))
        if basis in ("function-theorem", "function-refutation"):
            want = "PROVED" if basis == "function-theorem" else "REFUTED"
            self.assertEqual(row["function"]["status"], want)
            self.assertEqual((replayed["function"]["status"], replayed["function"]["conclusion"]), (want, conclusion))
        return row, run, replayed

    def counts(self, mode, expected):
        report = self.reports[mode]
        self.assertEqual(report["basisCounts"], expected)
        self.assertEqual(report["basisCounts"], dict(Counter(
            r["basis"] for r in report["functions"].values() if r["basis"])))

    def rejected(self, name, field):
        code, _, err = self.replays[name]
        self.assertEqual(code, 1, f"{name}: the forged index was accepted")
        self.assertIn("REPLAY_REJECTED", err)
        self.assertIn(field, err)

    def test_missing_semantics(self):
        # drop_nuw: the regions have no semantics for the nuw flag, so the theorem is not composed.
        row, _, _ = self.agree("default", "drop_nuw", "PROVED", "legacy-rewrite", RETURNS)
        self.assertEqual(row["function"], dict(status="REGIONS_PROVED", reason="composition: instruction-flags"))
        self.assertEqual(row["scope"], "Function")
        row, _, _ = self.agree("total", "drop_nuw", "REGIONS_PROVED", "regions", TOTAL)
        self.assertEqual((row["reason"], row["scope"]), ("legacy-conclusion-mismatch", "ValueSlice"))
        self.assertEqual((row["legacy"]["status"], row["legacy"]["withheld"]), ("PROVED", "conclusion-mismatch"))
        row, _, _ = self.agree("compiled", "drop_nuw", "REGIONS_PROVED", "regions", RETURNS)
        self.assertEqual((row["reason"], row["scope"]), ("legacy-compiled-transport", "ValueSlice"))
        self.assertEqual((row["legacy"]["status"], row["legacy"]["withheld"]), ("PROVED", "compiled-transport"))
        self.counts("default", {"legacy-rewrite": 2, "function-theorem": 1, "function-refutation": 1})
        self.counts("total", {"regions": 2, "function-theorem": 1, "function-refutation": 1})
        self.counts("compiled", {"regions": 2, "legacy-rewrite": 2})

    def test_kernel_proof(self):
        for mode, conclusion in (("default", RETURNS), ("total", TOTAL)):
            with self.subTest(mode=mode):
                row, _, replayed = self.agree(mode, "two_adjacent", "PROVED", "function-theorem", conclusion)
                self.assertEqual(row["scope"], "Function")
                self.assertEqual(row["legacy"]["status"], "PROVED")
                self.assertEqual(row["legacy"]["withheld"], "conclusion-mismatch" if mode == "total" else None)
                self.assertEqual(replayed["function"]["theorem"], row["function"]["theorem"])
                self.assertEqual("GMIR.Program.Total" in row["function"]["theorem"], mode == "total")

    def test_compiled_never_proves(self):
        rows = self.reports["compiled"]["functions"]
        held = [n for n, r in rows.items() if r["legacy"]["status"] == "PROVED"]
        self.assertEqual(sorted(held), ["drop_nuw", "two_adjacent"])
        for name in held:
            with self.subTest(name=name):
                row, run, _ = self.agree("compiled", name, "REGIONS_PROVED", "regions", RETURNS)
                self.assertEqual(row["reason"], "legacy-compiled-transport")
                self.assertEqual(row["legacy"]["withheld"], "compiled-transport")
                self.assertTrue(row["function"]["reason"].startswith("compiled-transport"), row["function"])
        # A legacy REFUTED is not withheld in the compiled mode: the kernel checked it.
        for name in ("add_nuw", "two_consumers_wrong"):
            with self.subTest(name=name):
                row, _, _ = self.agree("compiled", name, "REFUTED", "legacy-rewrite", RETURNS)
                self.assertIsNone(row["function"])

    def test_time_limit(self):
        # distinct_32: the older path skips the chain, and the theorem stops at the Lean time limit.
        row, _, replayed = self.agree("limit", "distinct_32", "UNKNOWN", "regions", TOTAL)
        self.assertEqual(row["reason"], "verifier-limit")
        self.assertEqual(row["function"]["status"], "UNKNOWN")
        self.assertTrue(row["function"]["reason"].startswith("verifier-limit"), row["function"])
        self.assertEqual((row["legacy"]["status"], row["legacy"]["reason"]), ("SKIPPED", "oversized pure GMIR"))
        self.assertFalse((Path(replayed["evidence"]) / "function.json").exists())
        # changed_48: the older path proves it. Its Lean time is near the limit, so the function-level
        # path can end either way. The legacy PROVED may never decide the row under --total.
        row, run, _ = self.entry("limit", "changed_48")
        self.assertEqual((row["legacy"]["status"], row["legacy"]["withheld"]), ("PROVED", "conclusion-mismatch"))
        if row["function"]["status"] == "UNKNOWN":
            self.assertTrue(row["function"]["reason"].startswith("verifier-limit"), row["function"])
            self.agree("limit", "changed_48", "UNKNOWN", "regions", TOTAL)
            self.assertEqual(row["reason"], "verifier-limit")
        else:
            self.agree("limit", "changed_48", "PROVED", "function-theorem", TOTAL)
        self.assertEqual(self.reports["limit"]["basisCounts"], dict(Counter(
            r["basis"] for r in self.reports["limit"]["functions"].values() if r["basis"])))
        self.assertGreaterEqual(self.reports["limit"]["basisCounts"]["regions"], 1)

    def test_legacy_refuted_under_total(self):
        # add_nuw: the regions have no semantics for the flag; only the older path refutes it.
        row, _, _ = self.agree("total", "add_nuw", "REGIONS_REFUTED", "regions", TOTAL)
        self.assertEqual((row["reason"], row["scope"]), ("legacy-conclusion-mismatch", "ValueSlice"))
        self.assertEqual((row["legacy"]["status"], row["legacy"]["withheld"]), ("REFUTED", "conclusion-mismatch"))
        self.assertTrue(row["function"]["reason"].startswith("refutation:"), row["function"])
        # two_consumers_wrong: the kernel refutes the function itself.
        row, _, _ = self.agree("total", "two_consumers_wrong", "REFUTED", "function-refutation", TOTAL)
        self.assertEqual(row["legacy"]["status"], "REFUTED")
        self.agree("default", "add_nuw", "REFUTED", "legacy-rewrite", RETURNS)
        self.agree("default", "two_consumers_wrong", "REFUTED", "function-refutation", RETURNS)

    def test_forged_index(self):
        for name, field in (
                ("status-total", ".basis"), ("status-compiled", ".basis"),
                ("theorem-default", ".status"), ("theorem-total", ".basis"), ("theorem-total-proved", ".status"),
                ("conclusion-default", ".conclusion"), ("conclusion-total", ".conclusion"),
                ("conclusion-legacy", ".conclusion"),
                ("legacy-status", ".legacy"), ("legacy-status-both", "legacy.status"),
                ("legacy-certificate", "certificate does not match the requested rewrite"),
                ("legacy-certificate-refuted", "certificate does not match the requested rewrite"),
                ("legacy-on-total", ".legacy"), ("legacy-on-total-returns", ".conclusion")):
            with self.subTest(name=name):
                self.rejected(name, field)

    # run.json names the certificate and the rewrite of another function as the legacy basis.
    # Strict replay builds the rewrite again from the snapshots of this function and refuses the pair.
    def test_forged_legacy_pair(self):
        self.rejected("legacy-pair", "legacy")


if __name__ == "__main__":
    unittest.main()
