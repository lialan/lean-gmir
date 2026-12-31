"""Two views of one physical register in one function: a vector and a part of it, or two types of one register.

`Production` runs the pairs of register_view_cases.py through `gmir diff` and strict replay. The entry registers and the
registers of an exit are examined separately, so an argument and a result can overlap. It also runs functions in which a
value depends on a write to another view: no region of them has a verdict.
"""
import unittest

import native_report
import region_fixtures as fx
import register_view_cases
import test_vector
import test_vector_flow
from flag_cases import REFUTED
from region_core.storage import ALIAS
from test_region_report import replay
from test_vector import entry_types, machine_errors


class Rules(unittest.TestCase):
    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_the_pairs_are_legal_machine_code(self):
        pairs = {**register_view_cases.build(), **register_view_cases.aliased()}
        for side in (0, 1):
            code, found, text = machine_errors({n: c[side] for n, c in pairs.items()})
            self.assertEqual((code, found), (0, []), text)


@fx.real_library_check
class Production(test_vector.Production):
    CASES = register_view_cases
    SHARDS = 3

    def test_the_verdicts_agree_with_langref(self):
        for name, (source, target, expected) in self.cases.items():
            types = entry_types(source, target)
            given = self.given(name, types) if expected == REFUTED else test_vector.marked_entry(types)
            with self.subTest(name):
                self.assertEqual(test_vector_flow.allowed(source, target, given), expected != REFUTED, given)

    def test_no_region_of_an_aliased_function_has_a_verdict(self):
        """The review of the draft found REGIONS_REFUTED with $vgpr0 as a free input of a function that writes it."""
        cases = {n: (*c, None) for n, c in register_view_cases.aliased().items()}
        out, rows = self.diff("aliased", cases)
        self.assertEqual(rows.keys(), cases.keys())
        for name, row in rows.items():
            with self.subTest(name):
                self.assertEqual((row["status"], row["reason"]), ("UNSUPPORTED", ALIAS), row)
                self.assertFalse(any(x["location"].startswith(("$vgpr0", "$vgpr1")) for x in row["entry"]["inputs"]))
                self.assertTrue(row["regions"])
                self.assertEqual({(r["status"], r["reason"]) for r in row["regions"]}, {("UNSUPPORTED", ALIAS)})
                self.assertNotIn("witnesses", row)
                self.assertFalse(any("counterexample" in r for r in row["regions"]))
                self.assertNotIn((row.get("function") or {}).get("status"), ("PROVED", "REFUTED"))
        code, answer, err = replay(out)
        self.assertEqual(code, 0, err)
        self.assertEqual({(x["proved"], x["refuted"], x["function"]) for x in native_report.manifests(out, answer)}, {(0, 0, None)})
        self.assertEqual(len(native_report.manifests(out, answer)), len(cases))

    # These need compositions and pairs of vector_cases.py.
    test_an_order_is_checked = None
    test_equal_outputs_are_checked = None
    test_the_counterexamples = None
    test_pairs_without_a_claim = None


if __name__ == "__main__":
    unittest.main()
