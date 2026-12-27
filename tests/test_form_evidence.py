"""F1 of Phase 2.7: the evidence of each form in docs/phase26/coverage.json (27D09, 27D12).

The gate of stage D compares `f1` with new outputs of the batches (`batch_d.py close`). These tests start no product
command. They examine the record itself, and they show that a changed word in it cannot make a result.
"""
from collections import Counter
import copy
import json
import re
import unittest

import form_evidence
import form_index
import form_probes

DOC = json.loads(form_index.INVENTORY.read_text())
F1 = DOC["f1"]
FORMS = {f["id"]: f for f in DOC["forms"]}


class Index(unittest.TestCase):
    def test_an_instruction_has_the_form_that_a_person_wrote(self):
        index = form_index.Index(DOC)
        for name, probe in form_probes.build().items():
            if not probe.body or FORMS[probe.form]["classification"] not in ("mandatory", "preserved", "deferred"):
                continue
            body, op = form_index.functions(form_probes.module({"probe": probe}, "before"))["probe"], probe.name.partition("-")[0]
            with self.subTest(name):
                found = [index.form(o, d, u, line) for o, d, u, line in form_index.instructions(body) if o == op]
                # One instruction has two forms here: with a freeze as its user or not, and in a standalone rewrite or a function. The
                # index sees one instruction only. Each of the four forms is outside of the denominator.
                want = {"PRES.IMPLICIT_DEF.vector": "DEF.IMPLICIT_DEF.vector",
                        "DEF.VECTOR_COMPRESS": "PRES.VECTOR_COMPRESS.adapter"}.get(probe.form, probe.form)
                self.assertIn(want, found)
                # The operands of a probe can come from the same opcode with another type, or from a full COPY of a register.
                self.assertLessEqual({*found} - {want}, {"BRIDGE.COPY"} if op == "COPY" else {"S." + want.partition(".")[2]}, found)

    def test_the_scope_of_a_function(self):
        index = form_index.Index(DOC)
        head = "bb.0:\n%0:_(s32) = COPY $vgpr0\n%1:_(p1) = COPY $vgpr1_vgpr2\n"
        for body, want in (("%2:_(s32) = G_ADD %0, %0\n", "in-scope"), ("%2:_(s32) = G_LOAD %1(p1) :: (load (s32), addrspace 1)\n", "out-of-scope"),
                           ("%2:_(<2 x s32>) = G_BUILD_VECTOR %0(s32), %0(s32)\n", "in-scope"), ("%2:_(s32) = S_ADD_I32 %0, %0\n", "out-of-scope")):
            with self.subTest(body):
                text = head.replace("%1:_(p1) = COPY $vgpr1_vgpr2\n", "" if "%1" not in body else "%1:_(p1) = COPY $vgpr1_vgpr2\n")
                self.assertEqual(index.scope(text + body)[0], want)


class Record(unittest.TestCase):
    def test_the_batch_references_match_the_cases_and_inventory(self):
        import batch_a
        import batch_b
        import batch_c

        counts = Counter()
        for module in (batch_a, batch_b, batch_c):
            doc = json.loads(module.RECORD.read_text())
            with self.subTest(batch=doc["batch"]):
                cases = doc["cases"]
                if module is batch_b:
                    cases = batch_b.preisel_reference(doc)["cases"]
                elif module is batch_c:
                    cases = batch_c.migrated_cases(cases)
                self.assertEqual({n: x["expected"] for n, x in cases.items()}, module.expectations())
                self.assertEqual(module.table(doc), module.RECORD.with_suffix(".md").read_text())
                counts.update(x["status"] for x in doc["cases"].values())
        self.assertEqual(counts, F1["totals"])

    def test_unchanged_pass_functions_are_explicit_and_unambiguous(self):
        import batch_a
        key = "1:functions:f"
        report = dict(forwardOnly=True, runs=[{}, dict(unchangedFunctions=["f"])], unchangedFunctions=1)
        row = dict(answer=dict(report=report, functions={}))
        table = batch_a.case_table(row)
        self.assertEqual(list(table), [key])
        self.assertEqual(table[key]["status"], "NO_GMIR_CHANGE")
        self.assertFalse(batch_a.table_of(row))
        report["unchangedFunctions"] = 2
        with self.assertRaisesRegex(ValueError, "count"):
            batch_a.case_table(row)
        report["runs"][1]["unchangedFunctions"].append("f")
        with self.assertRaisesRegex(ValueError, "duplicate"):
            batch_a.case_table(row)
        report["runs"][1]["unchangedFunctions"].pop()
        row["answer"]["functions"][key] = dict(status="REFUTED")
        with self.assertRaisesRegex(ValueError, "duplicate"):
            batch_a.case_table(row)

    def test_the_record_has_no_fault(self):
        self.assertEqual(form_evidence.faults(DOC), [])

    def test_each_form_has_one_row(self):
        self.assertEqual(F1["forms"].keys(), FORMS.keys())
        self.assertEqual(sum(f["classification"] == "mandatory" for f in FORMS.values()), 89)      # The denominator of F0.

    def test_each_mandatory_form_has_a_proof_and_a_refutation(self):
        """Each one is a case of an accepted batch, so strict replay accepted it, and its theorem is about the function."""
        for name, f in FORMS.items():
            if f["classification"] != "mandatory":
                continue
            row = F1["forms"][name]
            with self.subTest(name):
                self.assertEqual(row["evidence"].keys(), {"PROVED", "REFUTED"})
                for status, x in row["evidence"].items():
                    self.assertEqual(x["theorem"].startswith("¬") or "Refuted" in x["theorem"], status == "REFUTED", x["theorem"])
                    self.assertTrue(x["acceptance"])

    def test_a_form_without_support_says_so(self):
        for name, f in FORMS.items():
            if f["classification"] in ("deferred", "ambiguous", "version-inapplicable"):
                with self.subTest(name):
                    self.assertIsNotNone(F1["forms"][name]["firstWithoutEvidence"])

    def test_the_named_cases_are_in_the_batch_records(self):
        for which in form_evidence.BATCHES:
            saved = json.loads((form_evidence.ROOT / f"docs/phase27/batch-{which}.json").read_text())
            for name, row in F1["forms"].items():
                for status, x in row["evidence"].items():
                    if x["batch"] == which.upper():
                        with self.subTest(name, status=status):
                            self.assertEqual(saved["cases"][x["case"]]["status"], status)
                            self.assertTrue(all(x["case"] in saved["ledger"][n]["cases"] for n in x["acceptance"]))


class Changed(unittest.TestCase):
    """A hand edit of the record cannot close an issue or a form."""

    def says(self, text, edit):
        doc = copy.deepcopy(DOC)
        edit(doc)
        self.assertIn(text, "\n".join(form_evidence.faults(doc)))

    def test_vector_migration_preserves_the_archive_and_requires_function_proofs(self):
        import batch_c
        import batch_d

        saved = json.loads(batch_c.RECORD.read_text())
        cases = batch_c.migrated_cases(saved["cases"])
        self.assertEqual(saved, json.loads(batch_c.RECORD.read_text()))
        changed = {n for n, row in cases.items() if row != saved["cases"][n]}
        self.assertEqual(Counter(saved["cases"][n]["expected"] for n in changed), {"OPEN": 5, "VALID": 6})
        for name in changed:
            with self.subTest(name):
                row = cases[name]
                kind = "ChoiceProgram" if name.startswith("real_") else "Program"
                self.assertEqual((row["expected"], row["status"], row["scope"]), ("PROVED", "PROVED", "Function"))
                self.assertEqual(batch_d.restricted(row["theorem"]),
                                 f"GMIR.{kind}.RefinesOn Composition.old Composition.new (GMIR.EntryContract.Holds Composition.inputs)")
        saved["cases"]["c15_round_trip_back"]["expected"] = "VALID"
        with self.assertRaisesRegex(ValueError, "c15_round_trip_back"):
            batch_c.migrated_cases(saved["cases"])

    def test_the_refutation_may_change_its_input_but_must_keep_its_claim(self):
        import batch_d
        theorem = "GMIR.Program.RefutedInRange Refutation.old Refutation.new (GMIR.entryRegs [(32, 0, 1)])"
        row = dict(scope="Function", status="REFUTED", theorem=theorem, inputs={"$vgpr0": 1}, direction="new_refines_old")
        old = dict(ledger={"27B01": dict(state="PASS")}, cases={"f": row})
        new = copy.deepcopy(old)
        new["cases"]["f"].update(inputs={"$vgpr0": 2}, theorem=theorem.replace(", 1)", ", 2)"))
        self.assertEqual(batch_d.compare_batch(old, new), [])
        for field, value in (("theorem", theorem.replace("InRange", "")), ("status", "PROVED"), ("direction", "old_refines_new")):
            changed = copy.deepcopy(new)
            changed["cases"]["f"][field] = value
            self.assertTrue(batch_d.compare_batch(old, changed))
        migrated = copy.deepcopy(new)
        migrated["cases"]["f"]["theorem"] = ("GMIR.Program.RefutedInRangeOn Refutation.old Refutation.new "
                                               "(GMIR.EntryContract.Holds Refutation.inputs) (GMIR.entryRegs [(32, 0, 2)])")
        self.assertFalse(batch_d.compare_batch(old, migrated, migration=True))
        migrated["cases"]["f"]["theorem"] = migrated["cases"]["f"]["theorem"].replace("Refutation.inputs", "other")
        self.assertTrue(batch_d.compare_batch(old, migrated, migration=True))
        new["ledger"]["27B01"]["state"] = "NOT RUN"
        self.assertTrue(batch_d.compare_batch(old, new))
        del new["cases"]["f"]
        self.assertTrue(batch_d.compare_batch(old, new))

    def test_a_mandatory_form_needs_its_stages(self):
        self.says("S.BFX: mandatory, and no proof", lambda d: d["f1"]["forms"]["S.BFX"]["stages"].update(proof=False))
        self.says("S.BFX: no evidence row", lambda d: d["f1"]["forms"].pop("S.BFX"))

    def test_an_example_needs_an_accepted_case(self):
        def change(**row):
            return lambda d: d["f1"]["forms"]["V.SELECT.lane.wide"]["evidence"]["PROVED"].update(row)
        for row in (dict(observed="UNKNOWN"), dict(theorem=None), dict(acceptance=[])):
            with self.subTest(row):
                self.says("V.SELECT.lane.wide: the PROVED example has no accepted case", change(**row))

    def test_a_note_closes_no_issue(self):
        """D01 and F01 have no accepted case here, so the word `Close` alone would be a claim about later phases."""
        self.says("I03: the states are not those of the ledger", lambda d: d["f1"]["issues"]["I03"]["measured"]["acceptance"].update({"27B02": "FAIL"}))
        for name in ("D01", "D02", "F01", "X01"):
            with self.subTest(name):
                human = F1["issues"][name]["human"]
                self.assertEqual(human, {k: form_evidence.ISSUES[name][k] for k in ("title", "open", "recommendation")})
                self.assertEqual(F1["issues"][name]["measured"]["acceptance"], {})
                self.says(f"{name}: a recommendation to close without evidence",
                          lambda d, name=name: d["f1"]["issues"][name]["human"].update(recommendation="Close."))

    def test_a_form_without_support_gets_no_evidence(self):
        self.says("DEF.MEMORY: deferred, and it has all evidence", lambda d: d["f1"]["forms"]["DEF.MEMORY"].update(firstWithoutEvidence=None))

    def test_an_unmatched_name_is_reported(self):
        self.says("unmatched ledgerWithoutForm: ['27B99']", lambda d: d["f1"]["unmatched"].update(ledgerWithoutForm=["27B99"]))

    def test_the_comparison_finds_each_change(self):
        doc = copy.deepcopy(F1)
        doc["forms"]["S.BFX"]["cases"]["PROVED"] += 1
        self.assertEqual(len(list(form_evidence.differences(F1, doc))), 1)
        self.assertEqual(list(form_evidence.differences(F1, F1)), [])


class Export(unittest.TestCase):
    def test_the_rows_repeat_the_inventory(self):
        rows = [json.loads(json.dumps(x)) for x in form_evidence.rows(DOC)]
        self.assertEqual({x["id"] for x in rows if x["kind"] == "form"}, FORMS.keys())
        self.assertEqual({x["id"] for x in rows if x["kind"] == "issue"}, form_evidence.ISSUES.keys())
        for x in rows:
            source = F1["forms" if x["kind"] == "form" else "issues"][x["id"]]
            self.assertEqual({k: x[k] for k in source}, source)

    def test_the_trace_of_an_issue(self):
        """27D12: from I03 through the inventory to a case, its acceptance ID and its theorem."""
        lines = list(form_evidence.trace(DOC, "I03"))
        self.assertIn("27B02 PASS", lines[1])
        self.assertTrue([x for x in lines if re.match(r"S\.BFX: ", x)])
        found = [x for x in lines if re.match(r"  (PROVED|REFUTED): batch B, case \S+, .*27B\d\d.*GMIR\.", x)]
        self.assertGreaterEqual(len(found), 2 * len(F1["issues"]["I03"]["measured"]["forms"]))


if __name__ == "__main__":
    unittest.main()
