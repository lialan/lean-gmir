"""End-to-end tests for bounded proof search and directional replay."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin/gmir"
EX = ROOT / "examples"
SWAP = """inputs %x:_(f32), %y:_(f32)
%r:_(i1) = G_FCMP floatpred(ogt), %x, %y
ret %r
=>
%r:_(i1) = G_FCMP floatpred(olt), %y, %x
ret %r
"""


class Automatic(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)

    def write(self, name, text):
        path = self.work/name
        path.write_text(text)
        return path

    def cli(self, *args, code=0):
        p = subprocess.run([BIN, *args], cwd=self.work, capture_output=True, text=True, timeout=300)
        self.assertEqual(p.returncode, code, (p.stdout, p.stderr))
        return json.loads(p.stderr if code == 1 else p.stdout)

    def reject(self, body):
        def encode(obj):
            return json.dumps(obj, sort_keys=True, separators=(",", ":"))
        sha = hashlib.sha256(encode(body).encode()).hexdigest()
        path = self.write("changed", encode(dict(body=body, sha256=sha)) + "\n")
        self.assertEqual(self.cli("replay", path, code=1)["diagnostic"], "REPLAY_REJECTED")

    def checked(self, row, forward="PROVED", reverse="PROVED"):
        self.assertEqual(row["goal"], "equivalence")
        self.assertEqual(row["replay"], "ACCEPTED")
        for name, expected in (("forward", forward), ("reverse", reverse)):
            result = row[name]
            self.assertEqual(result["direction"], name)
            self.assertEqual(result["status"], expected)
            if expected in ("PROVED", "REFUTED"):
                self.assertEqual(result["replay"], "ACCEPTED")
                self.assertLessEqual(set(result["axioms"]), {"Classical.choice", "Quot.sound", "propext"})
            else:
                self.assertTrue(result["reason"])
                self.assertNotIn("proof", result)
                self.assertNotIn("replay", result)

    def test_compositions(self):
        text = SWAP.replace("%x", "%alpha").replace("%y", "%beta").replace(
            "ret %r", "%z:_(i8) = G_ZEXT %r\n%v:_(i8) = G_XOR %z, i8 29\nret %r, %v")
        good = self.write("first", text)
        bad = self.write("second", text.replace("i8 29", "i8 31", 1))
        single = self.cli("prove", good, "--equiv", "--explain")
        self.checked(single)
        self.assertEqual(single["status"], "PROVED")
        other = self.write("renamed", text)
        for i, paths in enumerate(((bad, other), (good, bad))):
            rows = self.cli("verify", *paths, "--equiv", "--explain", "--output", self.work/str(i))["results"]
            negative, positive = rows[::1 if i == 0 else -1]
            self.checked(positive)
            self.checked(negative, "REFUTED", "REFUTED")
            for d in ("forward", "reverse"):
                self.assertEqual(single[d], positive[d])
                self.assertEqual(positive[d]["strategy"], "semantics")
                self.assertEqual(positive[d]["explain"][-1]["outcome"], "selected")
                proof = negative[d]["proof"]
                self.assertEqual(proof["output"], 1)
                self.assertTrue(proof["observed"]["guard"])
                self.assertEqual(proof["observed"]["outputs"][0], ["0", "0"])

    def test_predicates(self):
        renamed = SWAP.replace("ogt", "uge").replace("olt", "ule").replace("%y", "%rhs")
        bad = SWAP.replace("olt", "ole")
        paths = [self.write(str(i), t) for i, t in enumerate((renamed, bad))]
        yes, no = self.cli("verify", *paths, "--equiv", "--output", self.work/"out")["results"]
        self.checked(yes)
        self.checked(no, "REFUTED", "REFUTED")
        w = no["forward"]["proof"]
        self.assertEqual(w["output"], 0)
        self.assertEqual(w["witness"]["%x"][0], w["witness"]["%y"][0])
        self.assertEqual(w["observed"]["outputs"], [["0", "1"]])

    def test_envelope(self):
        vector = SWAP.replace("f32", "<vscale x 4 x f32>").replace("i1", "<vscale x 4 x i1>")
        path = self.write("vector", vector)
        out = self.work/"out"
        yes, no = self.cli("verify", path, EX/"drop-nuw.mir", "--equiv", "--output", out)["results"]
        self.checked(yes)
        self.checked(no, "PROVED", "REFUTED")
        self.assertEqual(no["status"], "REFUTED")
        self.assertEqual(no["reverse"]["proof"]["witness"]["%x"][0], "ff")
        original = json.loads((out/yes["certificate"]).read_bytes())["body"]
        files = original["dependencies"]["files"]
        self.assertEqual(files["integration/proof.py"], hashlib.sha256((ROOT/"integration/proof.py").read_bytes()).hexdigest())
        for change in (lambda b: b.pop("reverse"),
                       lambda b: b.update(reverse=b["forward"]),
                       lambda b: b["reverse"].update(direction="forward"),
                       lambda b: b["dag"].update(guard=["defined", 32, 0]),
                       lambda b: b["layout"].update(scalable=8),
                       lambda b: b["forward"].update(axioms=[]),
                       lambda b: b["dependencies"]["files"].update({"integration/proof.py": "changed"})):
            body = deepcopy(original)
            change(body)
            self.reject(body)
        body = json.loads((out/no["certificate"]).read_bytes())["body"]
        body["reverse"]["proof"]["witness"]["%x"][0] = "00"
        self.reject(body)

    def test_partial_and_budget(self):
        text = (EX/"drop-nuw.mir").read_text().replace(
            "%r:", "%a:_(i8) = G_XOR %x, i8 42\n%r:").replace("G_ADD %x", "G_ADD %a")
        partial = self.write("partial", text)
        large = self.write("large", SWAP.replace("\n", ", %a:_(i8), %b:_(i8), %c:_(i8)\n", 1))
        out = self.work/"out"
        changed = text.replace("ret %r", "%s:_(i8) = G_ADD %x, i8 1\nret %r, %s")
        refuted = self.write("refuted", changed.replace(
            "%s:_(i8) = G_ADD", "%s:_(i8) = nuw G_ADD").replace(
            "%s:_(i8) = nuw G_ADD", "%s:_(i8) = G_ADD", 1))
        gap, ok, one, no = self.cli("verify", large, EX/"add-zero.mir", partial, refuted,
                                 "--equiv", "--explain", "--output", out)["results"]
        self.checked(no, "REFUTED", "UNKNOWN")
        self.assertEqual(no["status"], "REFUTED")
        self.assertEqual(gap["status"], "UNKNOWN")
        self.assertNotIn("certificate", gap)
        self.assertEqual(gap["forward"]["explain"][-1]["outcome"], "budget")
        self.checked(ok)
        self.checked(one, "PROVED", "UNKNOWN")
        self.assertEqual(one["status"], "UNKNOWN")
        self.checked(self.cli("replay", out/one["certificate"], "--rewrite", partial), "PROVED", "UNKNOWN")

    def test_matrix(self):
        paths = []
        for width in (16, 32, 64):
            for source, target in (("ogt", "olt"), ("oge", "ole")):
                ty = f"f{width}"
                scalar = SWAP.replace("f32", ty).replace("ogt", source).replace("olt", target)
                vector = scalar.replace(ty, f"<vscale x 4 x {ty}>").replace("i1", "<vscale x 4 x i1>")
                paths.extend((self.write(source+ty, scalar), self.write("v"+source+ty, vector)))
        rows = self.cli("verify", *paths, "--equiv", "--output", self.work/"out")["results"]
        self.assertEqual(len(rows), 12)
        for row in rows:
            self.checked(row)
            for d in ("forward", "reverse"):
                self.assertEqual(row[d]["assumptions"]["guard"], ["true"])
                self.assertEqual(row[d]["strategy"], "semantics")

    def test_unavailable(self):
        bad = self.write("unsupported", (EX/"xor.mir").read_text().replace("G_XOR", "G_LOAD"))
        result = self.cli("prove", bad, "--equiv", "--explain", code=3)
        self.assertEqual(result["status"], "UNSUPPORTED")
        self.assertEqual(result["explain"][0]["outcome"], "unavailable")
        self.assertEqual(self.cli("prove", self.write("broken", "missing"), "--equiv",
                                  code=2)["status"], "INVALID_INPUT")
        row = self.cli("prove", EX/"policy-wave.mir", "--equiv", code=3)
        self.checked(row, "PROVED", "UNSUPPORTED")

    def test_directional_choices(self):
        # Two independent source choices can both match one target value. The
        # reverse would need one source choice to match two different values.
        path = self.write("choices", """inputs %x:_(i8)
%a:_(i8) = G_FREEZE %x
%b:_(i8) = G_FREEZE %x
ret %a, %b
=>
%v:_(i8) = G_FREEZE %x
ret %v, %v
""")
        cert = self.work/"choices.gmir"
        row = self.cli("prove", path, "--equiv", "--certificate", cert)
        self.checked(row, "PROVED", "REFUTED")
        self.assertEqual(row["forward"]["proof"]["choices"], [0, 1])
        self.assertEqual(row["reverse"]["proof"]["witness"], [0, 1])
        witness = row["reverse"]["counterexample"]
        self.assertEqual(witness["inputs"], {"%x": "poison"})
        self.assertEqual(witness["outputs"], [[{"choice": 0}, 0], [{"choice": 0}, 1]])
        self.checked(self.cli("replay", cert, "--rewrite", path), "PROVED", "REFUTED")

    def test_export(self):
        path = self.write("swap", SWAP)
        source = subprocess.check_output([BIN, "export-lean", path], cwd=self.work, text=True)
        self.assertIn("FPBits.compare", source)
        lean = self.write("Export.lean", source + "\nexample : proposition := verified\n")
        checked = subprocess.check_output(["lake", "env", "lean", lean], cwd=ROOT, text=True)
        self.assertLessEqual(set(json.loads(checked)["checked"]), {"Classical.choice", "Quot.sound", "propext"})
