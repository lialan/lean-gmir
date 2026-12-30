"""Changed calculations that need a fact of their place, in functions with memory (28B10, 28A13.9, 28A14.9).

`Paths`, `Values` and `Kept` run the pairs of memory_context_cases.py through `gmir diff` and strict replay, and compare each
verdict with the interpreter of test_memory_forms.py. `Verifier` gives each production pair of the stage to MachineVerifier.
"""
import json
import unittest

import form_cases
import historical_cases
import legal_mir
import memory_context_cases
import native_report
import region_fixtures as fx
from flag_cases import PROVED
from region_core import evidence
from test_memory_forms import FormPairs

CASES = memory_context_cases.build()


def select(*ids):
    names = [n for i in ids for n in memory_context_cases.ID[i]]
    return {n: c for n, c in CASES.items() if any(n.startswith(x[:-1]) for x in names)}


class ContextPairs(FormPairs):
    SELECT = staticmethod(select)

    @native_report.retired(native_report.DOCUMENTS)
    def contexts(self, name):
        """The steps of the proof that have premises about the old side."""
        doc = json.loads((self.evidence(name) / "memory.json").read_bytes())
        return doc, [s for b in doc["blocks"] for s in b["steps"] if s.get("context")]

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_certificate_is_part_of_the_evidence(self):
        """A step with a context names a local certificate. Strict replay reads it from the evidence and proves it again."""
        found = 0
        for name, (_, _, expected) in self.cases.items():
            if expected == PROVED:
                doc, steps = self.contexts(name)
                for step in steps:
                    found += 1
                    for part in (step["certificate"], evidence.statement_name(step["certificate"])):
                        self.assertTrue((self.evidence(name) / part).is_file(), (name, part))
        self.assertGreater(found, 0)


class Paths(ContextPairs, unittest.TestCase):
    """The condition of a branch is a premise on one path."""
    IDS = ("28B10.path",)

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_condition_is_a_premise(self):
        for name in ("path_range", "path_loaded", "path_compare"):
            _, steps = self.contexts(name)
            self.assertTrue(any(s["context"]["conds"] for s in steps), name)

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_changed_condition_is_rejected(self):
        """The condition on the other edge, no condition, and a condition that the entry of the block does not have."""
        def other(d):
            rows = [c for b in d["blocks"] for s in b["steps"] if s.get("context") for c in s["context"]["conds"]]
            self.assertTrue(rows)
            for c in rows:
                c["value"] = not c["value"]

        def gone(d):
            for b in d["blocks"]:
                for s in b["steps"]:
                    if s.get("context"):
                        s["context"]["conds"] = []

        def unknown(d):
            for m in d["memories"]:
                m["conds"] = []
        for change in (other, gone, unknown):
            self.rejected("path_range", "memory.json", change, "Lean rejected")


class Values(ContextPairs, unittest.TestCase):
    """The ranges of several loaded values in one statement."""
    IDS = ("28B10.value",)

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_missing_equation_is_rejected(self):
        """Without the equation of an extension, the loaded value is any number and the local statement is another one."""
        def equations(d):
            rows = next(s for b in d["blocks"] for s in b["steps"] if s.get("context"))["from"]
            self.assertGreater(len(rows), 1)
            return rows
        for change in (lambda d: equations(d).pop(0), lambda d: equations(d).clear()):
            self.rejected("value_sum", "memory.json", change, "Lean rejected")


class Kept(ContextPairs, unittest.TestCase):
    """A fact at a join, in a loop and after a store."""
    IDS = ("28B10.keep",)


class Verifier(unittest.TestCase):
    # Two memory operands: MachineVerifier rejects the instruction, and the pipeline gives no verdict (28B04.5).
    ILLEGAL = {("vector_gap_two", 0), ("vector_gap_two_new", 1)}

    def test_each_pair_belongs_to_a_class(self):
        self.assertEqual(set(select(*memory_context_cases.ID)), set(CASES))
        self.assertEqual({i for c in (Paths, Values, Kept) for i in c.IDS}, set(memory_context_cases.ID))

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_each_function_is_valid_mir(self):
        rows = {(n, s): c[s] for part in (form_cases.build(), CASES) for n, c in part.items() for s in (0, 1)}
        rows |= {(n, s): x for n, (_, *bodies) in historical_cases.CASES.items() for s, x in enumerate(bodies)}
        legal = form_cases.module({f"f{k}": x for k, (key, x) in enumerate(rows.items()) if key not in self.ILLEGAL})
        self.assertIsNone(legal_mir.errors(fx.LLC, legal))
        for key in sorted(self.ILLEGAL):
            found = legal_mir.errors(fx.LLC, form_cases.module({"f": rows[key]}))
            self.assertIn("must have one mem operand", found or "", key)
        self.assertEqual(legal_mir.unnoticed(fx.LLC), [])


if __name__ == "__main__":
    unittest.main()
