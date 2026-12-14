from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from catalog import TOOL, pinned
from coverage_report import ordinary_rows


class Inventory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rules = pinned(TOOL / "rules.json")["rules"]

    def test_incomplete(self):
        for key in ("disjuncts", "unselected_disjuncts", "dnf"):
            r = deepcopy(next(r for r in self.rules if r["unselected_disjuncts"]))
            proofs = r["semantic_status"]["dnf_proofs"] if key == "dnf" else r[key][0]["proofs"]
            proofs.pop()
            with self.assertRaisesRegex(ValueError, "domain mismatch"):
                list(ordinary_rows(r))

    def test_duplicate(self):
        r = deepcopy(self.rules[0])
        maps = r["disjuncts"][0]["width_maps"]
        maps.append(maps[0])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            list(ordinary_rows(r))

    def test_mixed_dnf(self):
        rows = [x for r in self.rules for x in ordinary_rows(r)]
        self.assertEqual(sum(role == "dnf" and len(indices) > 1 for role, _, indices in rows), 2)

    def test_all_branches_required(self):
        from coverage_report import qualify
        from worker import canonical
        from catalog import carry
        d = carry()
        rows = [({}, [d]), ({}, [d, None]), ({}, [d, dict(d, guard=["defined",32,0])])]
        qualify(rows, {canonical(d): "sumAndCarry"})
        self.assertEqual([r["status"] for r,_ in rows], ["replayed","unverified","unverified"])
