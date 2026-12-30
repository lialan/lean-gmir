"""The basis of each row: report.json, run.json and strict replay agree.

Only a function theorem or refutation can decide a function claim.
Rejected indexes include attempts to restore a retired rewrite basis.
"""
from collections import Counter
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import legal_pairs
import native_report
import region_fixtures as fx
from slots import each
from test_region_replay import edit
from test_regions import chain, gmir


def setUpModule():
    # The subject is strict replay, tampering or the library audit.
    fx.real_library_checks()


RETURNS = "behavioral_refinement"
TOTAL = "total_on_admissible_inputs"
DECISIVE_BASES = ("function-theorem", "function-refutation")
NAMES = ("field_kept", "two_adjacent", "field_kept_wrong", "two_consumers_wrong")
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
    # Both sides keep a field with the size 0. LLVM defines no result for it, so there is no verdict about the function, and
    # the changed region next to it has a local one.
    field = "%n = G_SUB %y, %y\n%k = G_UBFX %y, %x, %n\n"
    for name, mask in (("field_kept", 15), ("field_kept_wrong", 7)):
        pairs[name] = tuple(fx.block(field + s + "\n%r = G_XOR %b, %y", "%r %k", 2)
                            for s in ("%a = G_AND %x, #255\n%b = G_AND %a, #15", f"%b = G_AND %x, #{mask}"))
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
                (d / (which + ".mir")).write_text(legal_pairs.text({n: pairs[n][k] for n in names}))
            run = gmir("diff", d / "before.mir", d / "after.mir", "--forward", "--output", root / mode, *flags,
                       env=environment(extra))
            if run.returncode:
                raise AssertionError(f"{mode}: {run.stdout}{run.stderr}")
            return root / mode
        # The runs share nothing. Each one starts its own Lean processes.
        cls.outputs = dict(zip(RUNS, each(diff, RUNS)))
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
        cls.replays = dict(zip(jobs, each(replay, jobs.values()), strict=True))

    @classmethod
    def forgeries(cls):
        """Name to (output, function, change of its run.json entry)."""
        def legacy_on_total(x):
            x.update(status="PROVED", basis="legacy-rewrite")

        return {
            "status-total": ("total", "field_kept", lambda x: x.update(status="PROVED")),
            "status-compiled": ("compiled", "two_adjacent", lambda x: x.update(status="PROVED")),
            "theorem-default": ("default", "field_kept", lambda x: x.update(basis="function-theorem")),
            "theorem-total": ("total", "field_kept", lambda x: x.update(basis="function-theorem")),
            "theorem-total-proved": ("total", "field_kept", lambda x: x.update(basis="function-theorem",
                                                                               status="PROVED")),
            "conclusion-default": ("default", "two_adjacent", lambda x: x.update(conclusion=TOTAL)),
            "conclusion-total": ("total", "two_adjacent", lambda x: x.update(conclusion=RETURNS)),
            "legacy-on-total": ("total", "field_kept", legacy_on_total),
            "direction": ("default", "two_adjacent", lambda x: x.update(direction="reverse")),
            "identity": ("default", "two_adjacent", lambda x: x.update(semanticKey="0" * 64)),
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
        for view in (row, run, replayed):
            self.assertNotIn("legacy", view)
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

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_machine_verifier_accepts_the_pairs(self):
        for mode in RUNS:
            for path in sorted((self.root / ("in-" + mode)).glob("*.mir")):
                with self.subTest(mode=mode, side=path.stem):
                    self.assertEqual(legal_pairs.rejected(path.read_text()), [])

    @native_report.retired(native_report.DOCUMENTS)
    def test_missing_semantics(self):
        for mode, conclusion in (("default", RETURNS), ("total", TOTAL), ("compiled", RETURNS)):
            row, _, _ = self.agree(mode, "field_kept", "REGIONS_PROVED", "regions", conclusion)
            self.assertEqual(row["scope"], "ValueSlice")
            if mode != "compiled":
                self.assertTrue(row["function"]["reason"].startswith("composition: unspecified-result"), row["function"])
                self.counts(mode, {"regions": 2, "function-theorem": 1, "function-refutation": 1})
        self.counts("compiled", {"regions": 4})

    @native_report.retired(native_report.DOCUMENTS)
    def test_kernel_proof(self):
        for mode, conclusion in (("default", RETURNS), ("total", TOTAL)):
            with self.subTest(mode=mode):
                row, _, replayed = self.agree(mode, "two_adjacent", "PROVED", "function-theorem", conclusion)
                self.assertEqual(row["scope"], "Function")
                self.assertEqual(replayed["function"]["theorem"], row["function"]["theorem"])
                self.assertEqual("GMIR.Program.Total" in row["function"]["theorem"], mode == "total")

    @native_report.retired(native_report.DOCUMENTS)
    def test_compiled_never_proves(self):
        for name in ("field_kept", "two_adjacent"):
            row, _, _ = self.agree("compiled", name, "REGIONS_PROVED", "regions", RETURNS)
            self.assertTrue(row["function"]["reason"].startswith("compiled-transport"), row["function"])
        for name in ("field_kept_wrong", "two_consumers_wrong"):
            self.agree("compiled", name, "REGIONS_REFUTED", "regions", RETURNS)

    def test_time_limit(self):
        # distinct_32: the older path skips the chain, and the theorem stops at the Lean time limit.
        row, _, replayed = self.agree("limit", "distinct_32", "UNKNOWN", "regions", TOTAL)
        self.assertEqual(row["reason"], "verifier-timeout")
        self.assertEqual(row["function"]["status"], "UNKNOWN")
        self.assertTrue(row["function"]["reason"].startswith("verifier-timeout"), row["function"])
        self.assertFalse((Path(replayed["evidence"]) / "function.json").exists())
        row, run, _ = self.entry("limit", "changed_48")
        if row["function"]["status"] == "UNKNOWN":
            self.assertTrue(row["function"]["reason"].startswith("verifier-timeout"), row["function"])
            self.agree("limit", "changed_48", "UNKNOWN", "regions", TOTAL)
            self.assertEqual(row["reason"], "verifier-timeout")
        else:
            self.agree("limit", "changed_48", "PROVED", "function-theorem", TOTAL)
        self.assertEqual(self.reports["limit"]["basisCounts"], dict(Counter(
            r["basis"] for r in self.reports["limit"]["functions"].values() if r["basis"])))
        self.assertGreaterEqual(self.reports["limit"]["basisCounts"]["regions"], 1)

    def test_local_refutation_is_not_a_function_refutation(self):
        for mode, conclusion in (("default", RETURNS), ("total", TOTAL)):
            row, _, _ = self.agree(mode, "field_kept_wrong", "REGIONS_REFUTED", "regions", conclusion)
            self.assertEqual(row["scope"], "ValueSlice")
            self.assertIsNone(row["function"])
            self.assertTrue(any(d.startswith("unspecified-result:") for d in row["diagnostics"]))
            self.assertEqual(row["regionCounts"], {"REGION_REFUTED": 1})
            path = self.outputs[mode] / self.runs[mode]["field_kept_wrong"]["path"]
            instance, = json.loads((path / "instances.json").read_text())["instances"]
            self.assertEqual(instance["instanceKey"], row["regions"][0]["instanceKey"])
            self.assertEqual(instance["status"], "REFUTED")
            self.assertTrue((path / instance["certificate"]).is_file())
            self.agree(mode, "two_consumers_wrong", "REFUTED", "function-refutation", conclusion)

    def test_forged_index(self):
        for name, field in (
                ("status-total", ".basis"), ("status-compiled", ".basis"),
                ("theorem-default", ".basis"), ("theorem-total", ".basis"), ("theorem-total-proved", ".status"),
                ("conclusion-default", ".conclusion"), ("conclusion-total", ".conclusion"),
                ("legacy-on-total", ".basis"), ("direction", ".direction"), ("identity", ".semanticKey")):
            self.rejected(name, field)


if __name__ == "__main__":
    unittest.main()
