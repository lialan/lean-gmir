"""Differential checks against the optional pinned consumer."""
from pathlib import Path
import random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from catalog import TOOL, bits, ordinary, pinned
from worker import call

sys.path.insert(0, str(TOOL))
from girs import precond


def fact_cases(widths, rng):
    masks = [(1 << w) - 1 for w in widths]
    yield [(0, 0) for _ in widths]
    for v in (0, 1, 2, -1, -2):
        yield [(~v & m, v & m) for m in masks]
    for i in range(len(widths)):
        for v in (0, 1, -1):
            yield [(~v & m, v & m) if i == j else (0, 0)
                   for j, m in enumerate(masks)]
    for _ in range(8):
        values = [rng.getrandbits(w) for w in widths]
        known = [rng.getrandbits(w) for w in widths]
        yield [(~v & k, v & k) for v, k in zip(values, known, strict=True)]


class GuardBridge(unittest.TestCase):
    def test_mapped_clauses(self):
        rng = random.Random(17)
        jobs, expected = [], []
        for r in pinned(TOOL / "rules.json")["rules"]:
            for clause in r["disjuncts"] + r["unselected_disjuncts"]:
                for widths in clause["width_maps"]:
                    m = dict(widths)
                    d = ordinary(r, m, clause=clause)
                    if d is None:
                        self.assertIn(r["source_json"]["op"],
                                      ("G_FPTOSI","G_FPTOUI","G_SITOFP","G_UITOFP"))
                        continue
                    ws = d["inputs"]
                    out = m[r["source_json"]["w"]]
                    rows, guards = [], []
                    for facts in fact_cases(ws, rng):
                        rows.append([[bits(w,o),bits(w,z),bits(w,o)]
                                     for w,(z,o) in zip(ws,facts,strict=True)])
                        guards.append(precond.eval_pred(clause["pred_json"], facts, ws, out))
                    jobs.append(dict(dag=d,samples=rows))
                    expected.append((r["id"], widths, guards))
        self.assertEqual(len(jobs), 591)
        for i in range(0, len(jobs), 16):
            results = call("evalBatch",jobs[i:i+16])
            for result, (name, widths, guards) in zip(results,expected[i:i+16],strict=True):
                with self.subTest(rule=name,widths=widths):
                    self.assertEqual([r["guard"] for r in result["rows"]], guards)
                    self.assertTrue(all(r["refines"] or not r["guard"] for r in result["rows"]))
