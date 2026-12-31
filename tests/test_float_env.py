"""The environment and the denormal modes in the programs of `region_float.program_of` (Phase 2.9, 29A09 to 29A12).

test_float_modes.py has the acceptance tests of the function pipeline. This file has the tests of the programs and of their
executor, which have a site for each operation, and of the bit operations in each mode. `Environment` uses Python only.
`Lean` compares the Lean functions with the Python executor. `Production` runs `gmir diff` and strict replay.
"""
import json
from pathlib import Path
import tempfile
import unittest

import native_report
import region_fixtures as fx
import mode_cases
import region_float as rf
from float_site_cases import CASES, trip
from mode_cases import PROVED, REFUTED, moded
from region_float import FORMATS, Unsupported
from test_regions import gmir

ROOT = Path(__file__).resolve().parents[1]
MODE_CASES = {name: case for name, case in mode_cases.build().items() if case[4] in (PROVED, REFUTED)}
def snapshot(lines, attribute=None):
    return moded({"f": (lines, attribute)})


def program(lines, attribute=None):
    return rf.program_of(snapshot(lines, attribute), "f")


class Environment(unittest.TestCase):
    @fx.real_library_check
    def test_strict_and_dynamic(self):
        """29A12: no program for `strictfp` or for a dynamic mode that an operation uses."""
        text = snapshot(trip("f16")).replace("attributes #1 = { ", "attributes #1 = { strictfp ")
        with self.assertRaisesRegex(Unsupported, "fp-environment: strictfp"):
            rf.program_of(text, "f")
        for attribute in ("dynamic", "float: ieee|dynamic"):
            with self.subTest(attribute=attribute), self.assertRaisesRegex(Unsupported, "a dynamic denormal mode"):
                program(trip("f16"), attribute)
        # A canonicalize has a program in each mode. `FPEnv.mandated` is the open point of an output flush.
        for attribute in ("preservesign|ieee", "ieee|preservesign", "preservesign"):
            program(MODE_CASES["canonicalize_flush"][2], attribute)


class Lean(unittest.TestCase):
    """This test runs `lake env lean`, so it needs the built library."""

    def test_the_lean_functions_give_the_same_results(self):
        rows, want = [], []
        for a, b, x, modes, reading, n, result, _ in mode_cases.SITES.values():
            flags = " ".join(str(v).lower() for v in reading)
            formats = " ".join(FORMATS[t].lean for t in (a, b) if t)
            name = "castIn" if b else "canonIn"
            rows.append(f"{name} (env {flags}) {' '.join(rf.LEAN[m] for m in modes)} {formats} {x} {n}")
            want.append(result)
        parts = [rows[k:k + 100] for k in range(0, len(rows), 100)]
        text = ("import GMIR.FPMode\nopen GMIR Lean\nset_option maxRecDepth 100000\n"
                "def env (w m s t : Bool) : FPEnv := ⟨fun _ _ _ => false, fun _ => none, w, m, s, t, false, false, false, false, fun _ _ x _ => x, fun _ _ xs _ => xs.headD 0, false⟩\n"
                + "".join(f"#eval IO.println (toJson ([{', '.join(p)}] : List Nat)).compress\n" for p in parts))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Values.lean"
            path.write_text(text)
            got = [x for line in fx.lean(path).splitlines() for x in json.loads(line)]
        self.assertEqual([(r, g, w) for r, g, w in zip(rows, got, want, strict=True) if g != w], [])


@fx.real_library_check
class Production(unittest.TestCase):
    """29A11: a bit operation in each mode, with `gmir diff` and strict replay. All tests use the evidence of one run.

    test_float_modes.py has the conversions in each mode, two environments, the limits and the forged evidence."""
    MODES = {"default": None, "flush": "preservesign", "positive": "positivezero", "flush32": "float: preservesign",
             "input": "ieee|preservesign", "dynamic": "dynamic"}

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        neg, right, wrong = *CASES["double_neg"][:2], CASES["drop_abs"][:2]
        cls.pairs = {"proved_" + k: ((neg, m), (right, m)) for k, m in cls.MODES.items()}
        cls.pairs["refuted_flush"] = tuple((x, "preservesign") for x in wrong)
        for k, side in enumerate(("before", "after")):
            (cls.root / (side + ".mir")).write_text(moded({n: p[k] for n, p in cls.pairs.items()}))
        cls.out = cls.root / "out"
        run = gmir("diff", cls.root / "before.mir", cls.root / "after.mir", "--forward", "--output", cls.out)
        if not (cls.out / "report.json").is_file():
            raise AssertionError(run.stdout + run.stderr)
        cls.rows = native_report.functions(cls.out)

    def found(self, name):
        return self.rows[name]["status"], (self.rows[name]["function"] or {}).get("status")

    def test_each_environment_has_its_own_verdict(self):
        """29A11: a bit operation does not depend on the mode. Each mode has its own claim about its own machine."""
        self.assertEqual(self.rows.keys(), self.pairs.keys())
        for k in self.MODES:
            self.assertEqual(self.found("proved_" + k), ("PROVED",) * 2, k)
        self.assertEqual(self.found("refuted_flush"), ("REFUTED",) * 2)
        self.assertEqual(len({self.rows["proved_" + k]["semanticKey"] for k in self.MODES}), len(self.MODES))

    def test_strict_replay(self):
        run = gmir("replay", "--evidence", self.out, "--strict")
        self.assertEqual(run.returncode, 0, run.stdout[-3000:] + run.stderr[-3000:])
        self.assertEqual(json.loads(run.stdout)["status"], "ACCEPTED")


if __name__ == "__main__":
    unittest.main()
