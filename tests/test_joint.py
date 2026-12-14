import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

TOOL = Path(__file__).resolve().parents[1] / ".consumer/tools/gisel-rule-synth"
sys.path.insert(0, str(TOOL))
from girs import mine_joint


class Publication(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "proofs").symlink_to(TOOL / "joint/proofs")
        self.db = json.loads((TOOL / "joint/rules.json").read_text())
        self.rule = self.db["rules"][-1]
        self.assertEqual(self.rule["id"], "joint_9e28056d92")
        self.db["rules"] = [self.rule]
        self.db["model"] = mine_joint.model()

    def emit(self, error=None, data=None):
        path = self.root / "rules.json"
        path.write_text(data or json.dumps(self.db))
        outputs = [self.root / ext for ext in ("td", "inc")]
        result = subprocess.run(
            [sys.executable, TOOL / "gi-rule-synth.py", "joint-emit",
             "--rules", path, "--td", outputs[0], "--inc", outputs[1]],
            capture_output=True, text=True, timeout=30,
        )
        if error:
            self.assertNotEqual(result.returncode, 0, "published invalid descriptor")
            self.assertIn(error, result.stderr)
            self.assertFalse(any(p.exists() for p in outputs))
        else:
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn(self.rule["id"] + "_Rule", outputs[1].read_text())

    def test_plan_opcode(self):
        self.rule["plan"]["new_instruction_dag"][0]["op"] = "G_OR"
        self.emit("plan mismatch")

    def test_original(self):
        self.emit()

    def test_output(self):
        self.rule["plan"]["output_replacements"][0]["value"] = ["n", 0, 0]
        self.emit("plan mismatch")

    def test_both_opcodes_and_current_stamp(self):
        for field in ("candidate", "plan"):
            self.rule[field]["new_instruction_dag"][0]["op"] = "G_OR"
        self.emit("fresh proof failed")

    def test_other_unsat(self):
        first = json.loads((TOOL / "joint/rules.json").read_text())["rules"][0]
        self.rule["proofs"][0]["smt2_file"] = first["proofs"][0]["smt2_file"]
        self.emit("query mismatch")

    def test_duplicate_slot(self):
        slots = self.rule["candidate"]["output_mapping"]
        slots.append(slots[-1])
        self.emit("duplicate output")

    def test_empty_domain(self):
        self.rule["plan"]["guards"]["width_maps"] = []
        self.rule["proofs"] = []
        self.emit("plan mismatch")

    def test_duplicate_key(self):
        self.emit("duplicate JSON key", '{"rules":[],' + json.dumps(self.db)[1:])

    def test_missing_proof(self):
        del self.rule["proofs"][0]["smt2_file"]
        self.emit("missing evidence")

    def test_relax(self):
        self.rule["plan"]["matched_instructions"][0]["action"] = "keep"
        self.emit("plan mismatch")

    def test_llt(self):
        self.rule["source"]["inputs"][0]["w"] = True
        self.emit("invalid scalar LLT")

    def test_profile_order(self):
        p = mine_joint.pin(self.db, {"rules": {self.rule["id"]: {"selection": "emitted"}}})
        p["baseline"]["order"] = []
        with self.assertRaisesRegex(ValueError, "profile mismatch"):
            mine_joint.generated(self.db, {"AMDGPU": p})
