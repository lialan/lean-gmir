from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from catalog import TOOL, obligations, pinned
from joint_check import checked_rules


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
