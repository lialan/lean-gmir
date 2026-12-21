"""The P0 opcode coverage inventory docs/phase26/coverage.json against the code and the acceptance documents."""
import json
from pathlib import Path
import re
import unittest

import region_fixtures  # noqa: F401  The import path of integration/.
from region_graph import FLAGS, PAIRS, opcode_table
from region_program import FLAGGED

ROOT = Path(__file__).resolve().parents[1]
INVENTORY = ROOT / "docs/phase26/coverage.json"
FIELDS = ["opcode", "issue", "operandShapes", "resultShapes", "flags", "semanticSource", "poisonAndUB",
          "nondeterminism", "parsing", "functionProof", "refutation", "replay", "limitations", "acceptance", "tests"]
# Opcodes that the program model has without an entry in region_opcodes.json: control flow and choice sites.
OUTSIDE = {"G_BR", "G_BRCOND", "G_PHI", "G_IMPLICIT_DEF", "IMPLICIT_DEF", "G_FREEZE", "G_ANYEXT"}


class Inventory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc = json.loads(INVENTORY.read_text())
        cls.rows = {r["opcode"]: r for r in cls.doc["opcodes"]}

    def test_there_is_one_inventory(self):
        self.assertEqual(len(self.rows), len(self.doc["opcodes"]))
        others = [p for p in (ROOT / "docs").rglob("*coverage*.json") if p != INVENTORY]
        self.assertEqual(others, [])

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
