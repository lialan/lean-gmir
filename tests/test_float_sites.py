"""Floating-point formats, constants and NaN results as programs with sites (Phase 2.9, 29A01 to 29A08).

Constant parsing uses LLVM APFloat through gmir-native. `Lean` runs the kernel: it checks
tests/RegionFloatSites.lean, and compares the Lean functions with stated results. test_region_float.py has the acceptance tests of the function pipeline.

The references here use the host only to test the integer code. The product code never does that.
"""
import json
from pathlib import Path
import re
import tempfile
import unittest

import native_report
import region_fixtures as fx
from float_site_cases import BITS, CASES, GAPS, HISTORY
from test_regions import gmir

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class Production(unittest.TestCase):

    @fx.real_library_check
    def test_function_verdicts_and_strict_replay(self):
        """`gmir diff` decides each function, also with a conversion or G_FCANONICALIZE, and strict replay accepts the evidence.

        The historical pair and the pairs of GAPS get no verdict, except those of native_report.NOW_DECIDED. The two commands recheck the
        library in the kernel, so one test uses one run for all pairs.
        """
        pairs = {**CASES, **BITS, **GAPS, "history": HISTORY}
        expected = {**{n: x[2] for n, x in CASES.items()}, **{n: x[2] for n, x in BITS.items()},
                    **{n: want == "PROVED" for n, want in native_report.NOW_DECIDED.items() if n in GAPS}}
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            for k, name in enumerate(("before", "after")):
                (d / (name + ".mir")).write_text(fx.module({n: p[k] for n, p in pairs.items()}))
            run = gmir("diff", d / "before.mir", d / "after.mir", "--forward", "--output", d / "out")
            self.assertTrue((d / "out/report.json").is_file(), run.stdout + run.stderr)
            rows = native_report.functions(d / "out")
            self.assertEqual(rows.keys(), pairs.keys())
            for name, row in rows.items():
                with self.subTest(name=name):
                    found = (row["function"] or {}).get("status")
                    if name not in expected:
                        self.assertNotIn(found, ("PROVED", "REFUTED"), row)
                        self.assertNotIn(row["status"], ("PROVED", "REFUTED", "NO_GMIR_CHANGE"), row)
                    elif expected[name] is None:
                        # Both sides are one program of bits. Their texts are different, so there is a claim (c558532b).
                        self.assertEqual((row["status"], found), ("PROVED",) * 2, row)
                    else:
                        self.assertEqual((row["status"], found), ("PROVED",) * 2 if expected[name] else ("REFUTED",) * 2, row)
            replay = gmir("replay", "--evidence", d / "out", "--strict")
            self.assertEqual(replay.returncode, 0, replay.stdout[-3000:] + replay.stderr[-3000:])
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")


class Lean(unittest.TestCase):
    """These tests run `lake env lean`, so they need the built library."""

    def test_theorems(self):
        output = fx.lean("tests/RegionFloatSites.lean")
        self.assertNotIn("sorry", output)
        audits = dict(re.findall(r"'([\w.']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output))
        for name, axioms in audits.items():
            self.assertLessEqual({a.strip() for a in axioms.split(",") if a.strip()}, AXIOMS, name)
        self.assertGreaterEqual(len(audits), 46)
        self.assertLessEqual({"RegionFloatSitesTest." + name for name in CASES}, audits.keys())

    def test_the_lean_functions_give_the_same_results(self):
        # Choice 46 names extra payload 5. Canonicalization keeps the operand payload unless a target specifies one.
        rows = ["castRun env .half .single 0x7c01 46", "canonRun env .half 0x7c01 0",
                "canonRun one .half 0x7c01 0", "FPFormat.half.classBit 0x7c01"]
        want = [0x7fc00005, 0x7e01, 0xfe05, 1]
        text = ("import GMIR.FPSemantics\nopen GMIR Lean\n"
                "def env : FPEnv := ⟨fun _ _ p => p == 5, fun _ => none, false, false, false, false, false, false, false, false, fun _ _ x _ => x, fun _ _ xs _ => xs.headD 0, false⟩\n"
                "def one : FPEnv := ⟨fun _ _ _ => false, fun _ => some (1, 5), false, false, false, false, false, false, false, false, fun _ _ x _ => x, fun _ _ xs _ => xs.headD 0, false⟩\n"
                f"#eval IO.println (toJson ([{', '.join(rows)}] : List Nat)).compress\n")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Values.lean"
            path.write_text("set_option maxRecDepth 100000\n".join(text.split("\n", 1)[:1]) + "\nset_option maxRecDepth 100000\n"
                            + text.split("\n", 1)[1])
            got = json.loads(fx.lean(path))
        self.assertEqual([r for r, g, w in zip(rows, got, want, strict=True) if g != w], [])


if __name__ == "__main__":
    unittest.main()
