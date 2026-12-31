"""The basis of each row: report.json and strict replay agree.

Only a function theorem or refutation can decide a function claim. Strict replay rejects a report with another claim.
"""
import json
import os
from pathlib import Path
import tempfile
import unittest

import legal_pairs
import native_report
import region_fixtures as fx
from slots import each
from test_regions import gmir


def setUpModule():
    # The subject is strict replay, tampering or the library audit.
    fx.real_library_checks()


RETURNS = "behavioral_refinement"
TOTAL = "total_on_admissible_inputs"
NAMES = ("field_kept", "two_adjacent", "field_kept_wrong", "two_consumers_wrong")
RUNS = {"default": [], "total": ["--total"]}


def environment(extra):
    env = {k: v for k, v in os.environ.items()
           if k not in ("GMIR_CONCLUSION", "GMIR_TRANSPORT", "GMIR_LEAN_SECONDS", "GMIR_CHUNK_CACHE")}
    return {**env, **extra}


def sources():
    pairs = fx.pairs()
    # Both sides keep a field with the size 0. LLVM defines no result for it, so no execution can decide the function.
    field = "%n = G_SUB %y, %y\n%k = G_UBFX %y, %x, %n\n"
    for name, mask in (("field_kept", 15), ("field_kept_wrong", 7)):
        pairs[name] = tuple(fx.block(field + s + "\n%r = G_XOR %b, %y", "%r %k", 2)
                            for s in ("%a = G_AND %x, #255\n%b = G_AND %a, #15", f"%b = G_AND %x, #{mask}"))
    return {n: pairs[n] for n in NAMES}


def replay(path):
    """Strict replay through the CLI. Return the exit code, the answer and stderr."""
    run = gmir("replay", "--evidence", path, "--strict", env=environment({}))
    return run.returncode, json.loads(run.stdout) if run.returncode == 0 else None, run.stderr


def compared(root, functions, *flags, module=fx.module, **form):
    """`gmir diff --forward` for name -> (old lines, new lines) in a fresh directory below `root`, and strict replay.

    Return the evidence directory, the rows of the report and the manifests of the replay, by name.
    """
    here = Path(tempfile.mkdtemp(dir=root))
    for k, side in enumerate(("before", "after")):
        (here / (side + ".mir")).write_text(module({n: p[k] for n, p in functions.items()}, **form))
    out = here / "out"
    run = gmir("diff", here / "before.mir", here / "after.mir", "--forward", *flags, "--output", out, env=environment({}))
    native_report.completed(run)
    return out, native_report.functions(out), {x["name"]: x for x in native_report.accepted(out, replay(out))}


class Basis(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        # The runs share nothing. Each one starts its own Lean processes.
        cls.runs = dict(zip(RUNS, each(lambda m: compared(cls.root, sources(), *RUNS[m], module=legal_pairs.text), RUNS)))

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_machine_verifier_accepts_the_pairs(self):
        for mode, (out, *_) in self.runs.items():
            for side in ("before", "after"):
                with self.subTest(mode=mode, side=side):
                    self.assertEqual(legal_pairs.rejected((out.parent / (side + ".mir")).read_text()), [])

    def test_each_row_has_the_basis_of_its_claim(self):
        for mode, conclusion in (("default", RETURNS), ("total", TOTAL)):
            _, rows, again = self.runs[mode]
            self.assertEqual(rows.keys(), set(NAMES))
            for name, status, basis in (("two_adjacent", "PROVED", "function-theorem"),
                                        ("two_consumers_wrong", "REFUTED", "function-refutation")):
                with self.subTest(name, mode=mode):
                    row = rows[name]
                    self.assertEqual((row["status"], row["scope"], row["basis"]), (status, "Function", basis))
                    self.assertTrue(native_report.stated(row["function"]), row["function"]["theorem"])
                    # A counterexample has no other conclusion, except that --total names the statement that it refutes.
                    self.assertEqual(row["conclusion"], "counterexample" if (mode, status) == ("default", "REFUTED") else conclusion)
                    self.assertEqual((again[name]["status"], again[name]["function"]), ("ACCEPTED", row["function"]))

    def test_a_function_without_a_claim_has_no_basis(self):
        for mode, (_, rows, again) in self.runs.items():
            for name in ("field_kept", "field_kept_wrong"):
                with self.subTest(name, mode=mode):
                    self.assertEqual((rows[name]["status"], rows[name]["basis"], rows[name]["function"]), ("UNKNOWN", None, None))
                    self.assertTrue(rows[name]["reason"])
                    self.assertIsNone(again[name]["function"])

    def test_forged_index(self):
        """Name to (output, function, changed fields of its row)."""
        forgeries = {
            "status": ("default", "field_kept", dict(status="PROVED")),
            "status-total": ("total", "field_kept", dict(status="PROVED")),
            "theorem": ("default", "field_kept", dict(basis="function-theorem")),
            "theorem-proved": ("total", "field_kept", dict(basis="function-theorem", status="PROVED")),
            "refuted": ("default", "two_consumers_wrong", dict(basis="function-theorem", status="PROVED")),
            "conclusion-default": ("default", "two_adjacent", dict(conclusion=TOTAL)),
            "conclusion-total": ("total", "two_adjacent", dict(conclusion=RETURNS)),
            "direction": ("default", "two_adjacent", dict(direction="old_refines_new")),
            "identity": ("default", "two_adjacent", dict(semanticKey="0" * 64))}

        def one(name):
            mode, function, change = forgeries[name]
            copy = native_report.forged(self.runs[mode][0], self.root / name, "report.json",
                                        lambda doc: doc["runs"][0]["functions"][function].update(change))
            return native_report.rejected(gmir("replay", "--evidence", copy, "--strict", env=environment({})))
        for name, found in zip(forgeries, each(one, forgeries)):
            with self.subTest(name):
                # The status PROVED needs a claim, and field_kept has none.
                without = forgeries[name][1] == "field_kept" and "status" in forgeries[name][2]
                self.assertEqual(found, ("LEAN_REPLAY_REJECTED", "missing recorded claim") if without else
                                 ("REPLAY_FAILED", "mismatched report.json"))


if __name__ == "__main__":
    unittest.main()
