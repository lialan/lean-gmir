import json
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin/gmir"
EX = ROOT / "examples"


class Commands(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.path = self.work / "case.mir"

    def cli(self, *args, code=0):
        result = subprocess.run([BIN, *args], cwd=self.work, capture_output=True,
                                timeout=180, text=True)
        self.assertEqual(result.returncode, code, (result.stdout, result.stderr))
        return json.loads(result.stdout if code != 1 else result.stderr)

    def test_slots(self):
        reply = self.cli("check", EX/"carry.mir")
        self.assertEqual(reply["status"], "CHECKED")
        self.assertEqual(reply["dag"]["outputs"], [
            [["n",0,0],["n",1,0]], [["n",2,0],["n",1,1]]])

    def test_eval(self):
        self.assertEqual(self.cli("eval", EX/"xor.mir", "--inputs", EX/"inputs.json"),
                         dict(status="EVALUATED", guard=True, refines=True, outputs=[["11","11"]]))
        for value, expected in [("01", False), ("poison", False), (["poison","ff","00"], True)]:
            self.path.write_text(json.dumps({"%x":"11","%y":value}))
            reply = self.cli("eval", EX/"xor.mir", "--inputs", self.path)
            self.assertIs(reply["guard"], expected)
        for bad in [{}, {"%x":"11","%y":["01","ff","00"]}]:
            self.path.write_text(json.dumps(bad))
            reply = self.cli("eval", EX/"xor.mir", "--inputs", self.path, code=2)
            self.assertEqual(reply["status"], "INVALID_INPUT")

    def test_shapes(self):
        original = (EX/"carry.mir").read_text()
        for old, new in [('"%pair.1"', '"%pair.2"'), ("[32, 1]", "[8, 1]"),
                         ('"%s", "%x"', '"%c", "%x"'), ('"%pair.0"', '"%s"'),
                         ('"inputs":', '"inputs": [], "inputs":'), ("[32]", "[true]")]:
            with self.subTest(old=old):
                self.path.write_text(original.replace(old, new))
                self.assertEqual(self.cli("check", self.path, code=2)["status"], "INVALID_INPUT")
        self.path.write_text(original.replace("G_ADD", "G_LOAD"))
        self.assertEqual(self.cli("check", self.path, code=3)["status"], "UNSUPPORTED")
