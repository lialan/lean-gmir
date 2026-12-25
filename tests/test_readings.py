"""The claims about operations without a result for some operands (GMIR/Reading.lean, Phase 2.7, B2 and B3).

`Lean` checks tests/RegionReading.lean, tests/RegionRange.lean and tests/RegionScalars.lean. `Production` runs a few pairs of field_cases.py and fixed_cases.py through
`gmir diff` in the default mode, with `--total`, and in the chunk mode, and then through strict replay.
"""
import json
from pathlib import Path
import re
import tempfile
import unittest

import region_fixtures as fx
import field_cases
import fixed_cases
import flag_cases
import legal_pairs
from slots import each
import test_flags
from test_region_compose import AXIOMS
from test_region_report import environment, replay
from test_regions import gmir

SOURCES = [(fx.ROOT / "tests" / name).read_text() for name in ("RegionReading.lean", "RegionRange.lean", "RegionScalars.lean")]
EACH = "GMIR.Program.RefinesInRangeOn Composition.old Composition.new (GMIR.EntryContract.Holds Composition.inputs)"
SOME = "GMIR.Program.RefutedInRangeOn Refutation.old Refutation.new (GMIR.EntryContract.Holds Refutation.inputs) (GMIR.entryRegs "
# The old side has an operation without a result for some operands.
PARTIAL = ("smulfix_dead", "umulfix_commutes", "ubfx_dynamic_dead", "sbfx_dynamic_both", "real_ubfx_s64")
WRONG = ("dynamic_field_sign", "umulfix_wrong_operand", "ubfx_dynamic_offset_wrong_size")
# Without a proof of the range there is no claim in each mode.
OPEN = ("ubfx_dynamic_offset_unbounded", "smulfix_is_mul_unbounded")
CONTROL = "add_nuw_drop"
MODES = {"default": (), "total": ("--total",), "chunks": ()}


class Lean(test_flags.Comparison, unittest.TestCase):
    def test_the_theorems(self):
        """Lean accepts each file, and its theorems use the standard axioms only."""
        for source in SOURCES:
            self.assertIsNone(re.search(r"\b(sorry|admit|native_decide|axiom)\b", source.replace("#print axioms", "")))
            output = "\n".join(self.lean(source.replace("import GMIR\n", "", 1)))
            named = re.findall(r"^#print axioms (\S+)$", source, re.M)
            self.assertGreater(len(named), 15)
            for name in named:
                found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output)
                self.assertTrue(found, name)
                self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, set(AXIOMS), name)


@fx.real_library_check
class Production(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root = cls.root = Path(tmp.name)
        known = {**field_cases.build(), **fixed_cases.build(), **flag_cases.build()}
        cases = {n: known[n] for n in (*PARTIAL, *WRONG, *OPEN, CONTROL)}
        for side, which in enumerate(("before", "after")):
            (root / (which + ".mir")).write_text(legal_pairs.text({n: c[side] for n, c in cases.items()}))

        def one(mode):
            extra = dict(GMIR_CHUNK_CACHE=str(root / "cache")) if mode == "chunks" else {}
            run = gmir("diff", root / "before.mir", root / "after.mir", "--forward", *MODES[mode],
                       "--output", root / mode, env=environment(extra))
            if run.returncode:
                raise AssertionError(run.stdout + run.stderr)
            code, answer, err = replay(root / mode)
            if code:
                raise AssertionError(err)
            again = {x["evidence"].split("/")[-1].split("-", 1)[1]: x for x in answer["manifests"]}
            return json.loads((root / mode / "report.json").read_text())["functions"], again
        cls.found = dict(zip(MODES, each(one, MODES)))

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_machine_verifier_accepts_the_pairs(self):
        for which in ("before", "after"):
            self.assertEqual(legal_pairs.rejected((self.root / f"{which}.mir").read_text()), [], which)

    def check(self, mode, name, status, theorem):
        rows, again = self.found[mode]
        with self.subTest(mode=mode, name=name):
            function = rows[name].get("function") or {}
            self.assertEqual((rows[name]["status"], function.get("status"), function.get("axioms")),
                             (status, status, AXIOMS), rows[name])
            self.assertTrue(function["theorem"].startswith(theorem), function["theorem"])
            self.assertEqual((again[name]["status"], again[name]["function"]["status"]), ("ACCEPTED", status))

    def test_resealed_range_inputs(self):
        from test_entry_contract import reject_inputs
        for mode in ("default", "total"):
            path, = (self.root / mode).glob("evidence/*-umulfix_wrong_operand")
            reject_inputs(self, path)

    def test_the_theorem_is_about_each_reading(self):
        for mode in ("default", "chunks"):
            for name in PARTIAL:
                self.check(mode, name, "PROVED", EACH)
            for name in WRONG:
                self.check(mode, name, "REFUTED", SOME)
            self.check(mode, CONTROL, "PROVED", "GMIR.Program.RefinesOn Composition.old Composition.new (GMIR.EntryContract.Holds Composition.inputs)")

    def test_there_is_no_claim_without_the_range(self):
        for mode, (rows, again) in self.found.items():
            for name in OPEN:
                with self.subTest(mode=mode, name=name):
                    self.assertNotIn(rows[name]["status"], ("PROVED", "REFUTED"))
                    self.assertIn("unspecified-result", json.dumps(rows[name]))
                    self.assertEqual((again[name]["status"], again[name].get("function")), ("ACCEPTED", None))

    def test_the_chunk_mode_was_used(self):
        rows = self.found["chunks"][0]
        for name in PARTIAL:
            self.assertEqual(rows[name]["function"]["transport"]["scheme"], "olean-chunks", name)

    def test_total_needs_the_range_of_the_old_side(self):
        """The rank certificate has no fact about the range, so the total conclusion has no proof for the old side."""
        rows, again = self.found["total"]
        for name in PARTIAL:
            with self.subTest(name):
                self.assertNotIn(rows[name]["status"], ("PROVED", "REFUTED"))
                self.assertNotIn((rows[name].get("function") or {}).get("status"), ("PROVED", "REFUTED"))
                self.assertIn("unspecified-result", json.dumps(rows[name]))
                self.assertFalse(again[name].get("function"))
        for name in WRONG:
            self.check("total", name, "REFUTED", "GMIR.Program.TotalRefutedInRange Refutation.old Refutation.new (GMIR.DefinedOn ")
        self.check("total", CONTROL, "PROVED", "GMIR.Program.Total Composition.old Composition.new")


if __name__ == "__main__":
    unittest.main()
