"""gfx1250 opcode batch B. Check the four byte selectors against the frozen pass output."""
from pathlib import Path
import tarfile
import tempfile
import unittest

import region_fixtures as fx
import families
import mir
import region_program
from region_replay import project
from test_amdgpu_integer import CASES
from test_choice_production import run_texts


@fx.real_library_check
class ByteBoundary(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = {row["id"]: row for row in CASES if row["id"].startswith("D")}
        needed = {row[side] + ".mir" for row in cls.rows.values() for side in ("before", "after")}
        with tarfile.open(fx.ROOT / "docs/gfx1250/snapshots.tar.xz") as files:
            cls.texts = {m.name: files.extractfile(m).read().decode() for m in files if m.name in needed}

    def graph(self, key):
        row = self.rows[key]
        return project(self.texts[row["after"] + ".mir"], row["function"], "new")[2]

    def test_unavailable_in_diff_and_replay(self):
        row = self.rows["D0-P"]
        with tempfile.TemporaryDirectory() as tmp:
            rows, (again,) = run_texts(Path(tmp) / "pair", [self.texts[row[k] + ".mir"] for k in ("before", "after")])
            result = rows[row["function"]]
            self.assertEqual(result["status"], "UNSUPPORTED")
            self.assertIn("target-model: " + row["opcode"], result["reason"])
            self.assertEqual((again["status"], again["claim"]["status"]), ("ACCEPTED", "UNSUPPORTED"))
            self.assertIsNone(again["function"])

    def test_selectors_are_opaque(self):
        for key, row in self.rows.items():
            if row["refusal"]:
                continue
            with self.subTest(case=key):
                graph = self.graph(key)
                self.assertFalse(graph.extensions)
                name = row["operations"][0]["opcode"]
                ins, = (i for i in graph.instrs if i["opKey"] == name)
                self.assertNotIn("semanticOrigin", ins)
                self.assertIn(f"target-model: {name}: no enabled extension for this operation",
                              ins["effects"]["unknowns"])
                with self.assertRaises(region_program.Unsupported):
                    region_program.Program(graph.doc)

    def test_operand_limits(self):
        with self.assertRaisesRegex(mir.Unsupported, "unmodeled operand or effect"):
            self.graph("D0-B")
        with self.assertRaisesRegex(mir.Unsupported, "unmodeled flag"):
            self.graph("D3-B")
        for key in ("D1-B", "D2-B"):
            with self.subTest(case=key):
                name = self.rows[key]["opcode"]
                ins, = (i for i in self.graph(key).instrs if i["opKey"].split()[0] == name)
                self.assertIn(f"target-model: {name}: unsupported operand shape", ins["effects"]["unknowns"])

    def test_undeclared_selector(self):
        old, unknown = "G_AMDGPU_CVT_F32_UBYTE0", "G_AMDGPU_CVT_F32_UBYTE4"
        self.assertIsNone(families.target_operation(unknown))
        row = self.rows["D0-P"]
        text = self.texts[row["after"] + ".mir"].replace(old, unknown)
        _, _, graph = project(text, row["function"], "new")
        ins, = (i for i in graph.instrs if i["opKey"] == unknown)
        self.assertEqual(ins["effects"]["unknowns"], ["unmodeled-target-opcode"])
        self.assertFalse(graph.extensions)
