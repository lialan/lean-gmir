"""The P0 opcode coverage inventory docs/phase26/coverage.json against the code and the acceptance documents."""
from fnmatch import fnmatchcase
import json
from pathlib import Path
import re
import unittest

import bit_cases
import choice_cases
import choice_flows
import control_cases
import division_cases
import flag_cases
import refinement_cases
import region_fixtures  # noqa: F401  The import path of integration/.
from region_graph import FLAGS, PAIRS, opcode_table
from region_program import FLAGGED
import shift_cases
import test_multi_result

ROOT = Path(__file__).resolve().parents[1]
INVENTORY = ROOT / "docs/phase26/coverage.json"
FIELDS = ["opcode", "issue", "operandShapes", "resultShapes", "flags", "semanticSource", "poisonAndUB",
          "nondeterminism", "parsing", "functionProof", "refutation", "replay", "limitations", "acceptance", "tests"]
# Opcodes that the program model has without a deterministic operation in integration/families/: control flow and choice sites.
OUTSIDE = {"G_BR", "G_BRCOND", "G_PHI", "G_IMPLICIT_DEF", "IMPLICIT_DEF", "G_FREEZE", "G_ANYEXT"}
# The definitions with a choice site. A function with one of them, or with an undef operand, is a `ChoiceProgram`.
SITES = {"G_IMPLICIT_DEF", "IMPLICIT_DEF", "G_FREEZE", "G_ANYEXT"}


def acceptance():
    """The opcodes in the pairs of each acceptance case. The ledger tables name the pairs of the packages B and D."""
    found = {}

    def add(case, pair):
        found.setdefault(case, set()).update(re.findall(r"\b(G_[A-Z0-9_]+|IMPLICIT_DEF)\b", str(pair[:2])))
    for table in (refinement_cases.build(), choice_cases.build(), choice_flows.build()):
        for name, pair in table.items():
            if re.match(r"[acd][0-9]{2}_", name):   # Another name is no acceptance case.
                add(name[:3].upper(), pair)
    part_b = {f"{k}:{n}": p for k, m in dict(flag=flag_cases, shift=shift_cases, division=division_cases,
                                             control=control_cases).items() for n, p in m.build().items()}
    for path, table in (("package-b.md", part_b), ("multi-result.md", test_multi_result.cases()),
                        ("bit-composition.md", bit_cases.build())):
        text = (ROOT / "docs/phase26" / path).read_text()
        for case, row in re.findall(r"^\| ([BD][0-9]{2}) \| (.*) \|$", text, re.M):
            for pattern in re.findall(r"`([^`]+)`", row):
                names = [n for n in table if fnmatchcase(n, pattern)]
                if not names:
                    raise AssertionError(f"{path}: {case} names no pair {pattern}")
                for name in names:
                    add(case, table[name])
    return found


class Inventory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc = json.loads(INVENTORY.read_text())
        cls.rows = {r["opcode"]: r for r in cls.doc["opcodes"]}

    def test_there_is_one_inventory(self):
        self.assertEqual(len(self.rows), len(self.doc["opcodes"]))
        others = [p for p in (ROOT / "docs").rglob("*coverage*.json") if p != INVENTORY]
        self.assertEqual(others, [ROOT / "docs/pre-isel/coverage.json"])
        benchmark = json.loads(others[0].read_bytes())
        self.assertEqual(benchmark["schema"], "PreISelBenchmark/v1")
        self.assertNotIn("opcodes", benchmark)

    def test_each_entry_has_each_field(self):
        for name, row in self.rows.items():
            with self.subTest(name):
                self.assertEqual(list(row), FIELDS)
                self.assertTrue(all(row[k] not in (None, "") for k in FIELDS if k not in ("flags",)), row)

    def test_each_issue_has_its_opcodes(self):
        issues = [i for p in self.doc["packages"].values() for i in p]
        self.assertEqual(sorted(issues), sorted(self.doc["documents"]))
        self.assertEqual({r["issue"] for r in self.rows.values()}, set(issues) - {"C02"})
        want = {"M01": PAIRS, "M02": {"G_MERGE_VALUES", "G_UNMERGE_VALUES", "G_EXTRACT", "G_INSERT", "G_BITCAST"},
                "I02": {"G_SHL", "G_LSHR", "G_ASHR"}, "I04": {"G_UDIV", "G_SDIV", "G_UREM", "G_SREM"}}
        for issue, ops in want.items():
            self.assertEqual({n for n, r in self.rows.items() if r["issue"] == issue}, set(ops), issue)

    def test_the_opcodes_are_modeled(self):
        modeled = set(opcode_table()["operations"])
        for name in self.rows:
            with self.subTest(name):
                self.assertTrue(name in modeled or name in OUTSIDE or name == "G_SELECT", name)

    def test_the_flags_are_those_of_the_model(self):
        for name, row in self.rows.items():
            legal = sorted(f for f, ops in FLAGS.items() if name in ops) if name in FLAGGED else []
            with self.subTest(name):
                self.assertEqual(sorted(row["flags"]), legal)

    def test_the_sources_and_tests_exist(self):
        for name, row in self.rows.items():
            for path in [*row["semanticSource"], *row["tests"]]:
                with self.subTest(name=name, path=path):
                    self.assertTrue((ROOT / path.partition(":")[0]).is_file(), path)

    def test_the_acceptance_cases_are_those_with_the_opcode(self):
        """Both directions: a row lists a case exactly if a pair of the case has the opcode."""
        found = acceptance()
        self.assertEqual(sorted(found), [f"{p}{k:02d}" for p, n in dict(A=9, B=28, C=19, D=20).items()
                                         for k in range(1, n + 1)])
        for name, row in self.rows.items():
            with self.subTest(name):
                self.assertEqual(row["acceptance"], sorted(c for c, ops in found.items() if name in ops))
                self.assertTrue(row["acceptance"])
        for case, ops in found.items():
            with self.subTest(case):
                self.assertTrue(ops & self.rows.keys())

    def test_the_function_proposition(self):
        """`region_program.programs` selects the program model by the choice sites."""
        for name, row in self.rows.items():
            with self.subTest(name):
                text = row["functionProof"]
                self.assertEqual("GMIR.Program.Refines" not in text, name in SITES)
                self.assertIn("GMIR.ChoiceProgram.Refines", text)

    def test_each_acceptance_case_is_in_its_document(self):
        """The document of the issue, or the ledger of the package, names the case or a range such as `C01 to C16`."""
        def cases(path):
            text = (ROOT / path).read_text()
            found = set(re.findall(r"\b[A-D][0-9]{2}\b", text))
            for p, a, b in re.findall(r"\b([A-D])([0-9]{2}) to \1([0-9]{2})\b", text):
                found |= {f"{p}{k:02d}" for k in range(int(a), int(b) + 1)}
            return found
        texts = {i: cases(p) for i, p in self.doc["documents"].items()}
        ledgers = {k: cases(p) for k, p in self.doc["ledgers"].items()}
        for name, row in self.rows.items():
            for case in row["acceptance"]:
                with self.subTest(name=name, case=case):
                    self.assertRegex(case, r"^[A-D][0-9]{2}$")
                    self.assertIn(case, texts[row["issue"]] | ledgers.get(case[0], set()))


if __name__ == "__main__":
    unittest.main()
