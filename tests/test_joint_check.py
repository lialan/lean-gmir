from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from catalog import TOOL, obligations, pinned
from joint_check import checked_rules
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


@real_library_check
class JointCheck(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rules = pinned(TOOL/"joint/rules.json")["rules"]
        cls.certs = [dict(status="proved",dag=d) for _,_,kind,d in obligations() if kind == "joint"]

    def test_exact_catalog(self):
        checked = checked_rules(self.rules, self.certs)
        self.assertEqual(len(checked), 21)
        self.assertEqual(len(self.certs), 42)
        for r, original in zip(checked,self.rules,strict=True):
            self.assertEqual(r["plan"], {"original_only":False, **original["plan"]})

    def test_historical_plans(self):
        from archive import snapshot
        from joint_check import reconstruct
        rules, _ = snapshot()
        r = next(r for r in rules if r["id"] == "joint_38836f69da")
        self.assertEqual(r["plan"]["guards"]["width_maps"], [[[64,64]], [[64,16]], [[64,32]]])
        # Adding the invalid width back to both records must fail too.
        r["proofs"].append(dict(width_map=[[64,8]]))
        r["plan"]["guards"]["width_maps"].append([[64,8]])
        with self.assertRaisesRegex(ValueError, "joint domain"):
            reconstruct(r)

    def test_immediate_domain(self):
        from joint_check import width_maps
        node = dict(op="G_SEXT_INREG", ws=[32], attr=16)
        self.assertEqual(width_maps([], [node]), [[[32,32]], [[32,64]]])
        for x in (False, 0, -1, 32, 33):
            with self.assertRaisesRegex(ValueError, "in-register"):
                width_maps([], [dict(node, attr=x)])

    def test_coordinated_domain_loss(self):
        rule = deepcopy(next(r for r in self.rules if len(r["proofs"]) > 1))
        rule["proofs"].pop()
        rule["plan"]["guards"]["width_maps"].pop()
        certs = [dict(status="proved",dag=d) for name,_,_,d in obligations()
                 if name == rule["id"]][:-1]
        with self.assertRaisesRegex(ValueError, "joint domain"):
            checked_rules([rule], certs)

    def test_forged_decrease(self):
        rule = deepcopy(next(r for r in self.rules[:-1] if r["plan"].get("original_only")))
        certs = [dict(status="proved",dag=d) for name,_,_,d in obligations() if name == rule["id"]]
        cost = rule["candidate"]["estimated_cost"]
        cost["before"] += 1
        cost["gain"] += 1
        rule["plan"]["original_only"] = False
        with self.assertRaisesRegex(ValueError, "joint cost"):
            checked_rules([rule], certs)

    def test_corrupt_descriptor(self):
        for key, value in [("anchor",0), ("original_only",False), ("match_order",[]),
                           ("preserved_bindings",[]), ("erase_candidates",[])]:
            rule = deepcopy(self.rules[-1])
            rule["plan"][key] = value
            with self.assertRaisesRegex(ValueError,"joint plan"):
                checked_rules([rule], self.certs[-1:])

    def test_distinguish_plan_and_statement(self):
        rule = deepcopy(self.rules[-1])
        rule["plan"]["new_instruction_dag"][0]["op"] = "G_OR"
        with self.assertRaisesRegex(ValueError,"joint plan"):
            checked_rules([rule], self.certs[-1:])
        rule["candidate"]["new_instruction_dag"][0]["op"] = "G_OR"
        with self.assertRaisesRegex(ValueError,"proof binding"):
            checked_rules([rule], self.certs[-1:])

    def test_guard_and_retention(self):
        for key, value in [("relax_flags",[]), ("reused_source_instructions",[]),
                           ("required_guards",{})]:
            rule = deepcopy(self.rules[-1])
            rule["candidate"][key] = value
            with self.assertRaisesRegex(ValueError,"joint (retention|guard)"):
                checked_rules([rule], self.certs[-1:])

    def test_coverage(self):
        for certs in (self.certs[:-1], self.certs*2, self.certs[::-1],
                      [*self.certs[:-1],dict(self.certs[-1],status="unknown")]):
            with self.assertRaises(ValueError):
                checked_rules(self.rules,certs)
