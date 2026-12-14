"""Differential checks against the optional pinned consumer."""
from pathlib import Path
import random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from catalog import TOOL, bits, ordinary, pinned
from worker import call

sys.path.insert(0, str(TOOL))
from girs import precond, valuefacts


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
                    self.assertIsNotNone(d)
                    ws = d["inputs"]
                    out = m[r["source_json"]["w"]]
                    rows, guards = [], []
                    cases = list(fact_cases(ws, rng))
                    if d["guard"][0] in ("fits32", "integral32"):
                        for value in [0x80000000, 0x3f800000, 0x3fc00000, 0xbf800000,
                                      0x7f800000, 0x7fc00000, 0x1000000, 0x1000001,
                                      0x1000002, 0xff000000, 0x80000100]:
                            cases.append([(~value & 0xffffffff, value)])
                        for _ in range(200):
                            mask = rng.getrandbits(32)
                            value = rng.getrandbits(32) & mask
                            cases.append([(mask ^ value, value)])
                    for facts in cases:
                        rows.append([[bits(w,o),bits(w,z),bits(w,o)]
                                     for w,(z,o) in zip(ws,facts,strict=True)])
                        if d["guard"] == ["integral32"]:
                            # The theorem quantifies concrete values. Unknown class
                            # facts cannot discharge its premise at a use site.
                            facts = [valuefacts.concrete(facts[0], facts[0][1], 32)]
                        guards.append(precond.eval_pred(clause["pred_json"], facts, ws, out))
                    jobs.append(dict(dag=d,samples=rows))
                    expected.append((r["id"], widths, guards))
        self.assertEqual(len(jobs), 595)
        for i in range(0, len(jobs), 16):
            results = call("evalBatch",jobs[i:i+16])
            for result, (name, widths, guards) in zip(results,expected[i:i+16],strict=True):
                with self.subTest(rule=name,widths=widths):
                    self.assertEqual([r["guard"] for r in result["rows"]], guards)
                    self.assertTrue(all(r["refines"] or not r["guard"] for r in result["rows"]))
