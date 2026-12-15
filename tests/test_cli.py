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

    def test_unknown(self):
        path = self.work / "missing.gmir"
        self.assertEqual(self.cli("prove", EX/"unknown.mir", "--certificate", path),
                         dict(status="UNKNOWN"))
        self.assertFalse(path.exists())
        self.assertEqual(self.cli("replay", path, code=1)["diagnostic"], "TOOL_ERROR")

    def test_refutation(self):
        reply = self.cli("prove", EX/"weak.mir")
        self.assertEqual(reply["status"], "REFUTED")
        proof = reply["proof"]
        self.path.write_text(json.dumps(proof["witness"]))
        row = self.cli("eval", EX/"weak.mir", "--inputs", self.path)
        self.assertEqual(row, dict(status="EVALUATED", **proof["observed"]))
        self.assertTrue(row["guard"])
        self.assertFalse(row["refines"])
        body = reply["certificate"]["body"]
        self.package(body)
        self.assertEqual(self.cli("replay", self.path)["status"], "REFUTED")
        body["proof"]["witness"]["%y"] = ["00","ff","00"]
        self.reject(body)

    def package(self, body):
        import hashlib
        def encode(obj):
            return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()
        package = dict(body=body, sha256=hashlib.sha256(encode(body)).hexdigest())
        self.path.write_bytes(encode(package) + b"\n")

    def reject(self, body):
        self.package(body)
        self.assertEqual(self.cli("replay", self.path, code=1)["diagnostic"], "REPLAY_REJECTED")

    def test_binding(self):
        result = self.cli("prove", EX/"carry.mir", "--certificate", self.path)
        self.assertEqual(result["status"], "PROVED")
        original = self.path.read_bytes()
        self.assertEqual(self.cli("replay", self.path)["status"], "PROVED")
        for corrupted in (original[:-4], b"{}", b"\xff", original.replace(b"PROVED", b"REFUTED")):
            self.path.write_bytes(corrupted)
            self.assertEqual(self.cli("replay", self.path, code=1)["diagnostic"], "REPLAY_REJECTED")
        for field, value in (("guard", ["defined","%x"]), ("outputs", [["%c","%pair.1"],["%s","%pair.0"]]),
                             ("inputs", [["%y",32],["%x",32]])):
            body = json.loads(original)["body"]
            change = json.loads(body["rewrite"])
            change[field] = value
            body["rewrite"] = json.dumps(change)
            self.reject(body)
        body = json.loads(original)["body"]
        body["dependencies"]["lean"] = "other"
        self.reject(body)
        body = json.loads(original)["body"]
        body["rewrite"] = (EX/"weak.mir").read_text()
        body["dag"] = self.cli("check", EX/"weak.mir")["dag"]
        self.reject(body)

    def test_export_and_kernel(self):
        import hashlib
        case = EX/"neutral.mir"
        body = self.cli("prove", case)["certificate"]["body"]
        self.assertEqual(body["status"], "PROVED")
        source = subprocess.check_output([BIN, "export-lean", case], cwd=self.work, text=True)
        dag = json.loads(source.split('gmir% r#"', 1)[1].split('"#', 1)[0])
        self.assertEqual(dag, self.cli("check", case)["dag"])
        path = self.work/"Independent.lean"
        path.write_text(source + "\nexample : rewrite.Valid := verified\n")
        subprocess.run(["lake", "env", "lean", path], cwd=ROOT, check=True, timeout=90)
        # Substitute an inapplicable proof step and recompute both public hashes.
        body["proof"]["steps"][0] = "sameValue"
        forged = source.rstrip("\n").replace("simp only [Expr.eval]\n    exact neutralRight _ _ _ (by decide)",
                                             "exact sameValue _") + "\n"
        body["lean"] = hashlib.sha256(json.dumps(forged).encode()).hexdigest()
        self.package(body)
        error = self.cli("replay", self.path, code=1)
        self.assertEqual(error["diagnostic"], "REPLAY_REJECTED")
        self.assertIn("Lean rejected proof", error["reason"])
