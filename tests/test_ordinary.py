import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

TOOL = Path(__file__).resolve().parents[1] / ".consumer/tools/gisel-rule-synth"
sys.path.insert(0, str(TOOL))
from girs import ir, known, smt


class Mandatory(unittest.TestCase):
    def setUp(self):
        self.db = json.loads((TOOL / "rules.json").read_text())
        self.rule = next(r for r in self.db["rules"] if r["id"] == "synth_xor_535a60d9")
        self.db["rules"] = [self.rule]

    def test_coverage(self):
        db = json.loads((TOOL / "rules.json").read_text())
        keys = {(r["id"], role, i, m) for r in db["rules"]
                for role, i, m, _, _ in known.obligations(r)}
        self.assertEqual([sum(k[1] == role for k in keys)
                          for role in ("disjuncts", "unselected_disjuncts", "dnf")],
                         [557, 38, 555])

    def test_unknown(self):
        original = copy.deepcopy(self.db)
        for index in (0, 1, 4, 7):
            audit = []
            backend = smt.Z3Backend()
            solve = backend.check

            def inject(*args, **kwargs):
                if len(audit) == index:
                    return smt.Result("unknown")
                return solve(*args, **kwargs)

            with tempfile.TemporaryDirectory() as d, patch.object(backend, "check", inject):
                with self.assertRaisesRegex(ValueError, "unknown"):
                    known.refresh(self.db, backend, d, audit)
                self.assertEqual(list(Path(d).iterdir()), [])
                self.assertEqual(self.db, original)
                self.assertEqual(len(audit), 8)
                self.assertEqual(audit[index][-1], "unknown")

    def test_duplicate_or_empty(self):
        for maps in ([], [[[8, 8]]] * 2, [[[8, 8], [8, 16]]]):
            self.rule["disjuncts"][0]["width_maps"] = maps
            with self.assertRaises(ValueError):
                list(known.obligations(self.rule))

    def test_repeated_definitions(self):
        for op, w in (("G_FREEZE", 8), ("G_ANYEXT", 16)):
            expr = (op, w, ("var", 0))
            self.rule["source_json"] = ir.to_json(("G_XOR", w, expr, expr))
            for flag in (True, False):
                self.rule["needs_one_use"] = flag
                with self.assertRaisesRegex(ValueError, "structural"):
                    list(known.obligations(self.rule))
