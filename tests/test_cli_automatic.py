"""End-to-end tests for bounded proof search and directional replay."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import COMMAND_LIMIT, real_library_check
else:
    from library_isolation import COMMAND_LIMIT, real_library_check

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
        # A command rechecks the library in the kernel up to two times (proof.LIBRARY_LIMIT).
        p = subprocess.run([BIN, *args], cwd=self.work, capture_output=True, text=True, timeout=COMMAND_LIMIT)
        self.assertEqual(p.returncode, code, (p.stdout, p.stderr))
        return json.loads(p.stderr if code == 1 else p.stdout)

    def reject(self, evidence):
        path = self.write("changed", json.dumps(evidence, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n")
        self.assertEqual(self.cli("replay", path, code=1)["diagnostic"], "REPLAY_REJECTED")

    def checked(self, row, forward="PROVED", reverse="PROVED", directions=("new_refines_old", "old_refines_new")):
        self.assertEqual(row["goal"], "equivalence")
        self.assertEqual(row["replay"], "ACCEPTED")
        for name, expected, direction in zip(("forward", "reverse"), (forward, reverse), directions, strict=True):
            result = row[name]
            self.assertEqual(result["direction"], direction)
            self.assertEqual(result["status"], expected)
            if expected in ("PROVED", "REFUTED"):
                self.assertEqual(result["replay"], "ACCEPTED")
                self.assertEqual("witness" in result, expected == "REFUTED")
            else:
                self.assertTrue(result["reason"])
                self.assertNotIn("witness", result)
                self.assertNotIn("replay", result)

    @real_library_check
    def test_standalone_directions(self):
        for path in (EX/"add-zero.mir", self.write("swap", SWAP)):
            row = self.cli("prove", path, "--equiv")
            self.checked(row)
            self.assertEqual(row["status"], "PROVED")
            for d in ("forward", "reverse"):
                self.assertEqual(row[d]["assumptions"]["guard"], ["true"])
        drop = EX/"drop-nuw.mir"
        forward = self.cli("prove", drop)
        self.assertEqual(forward["status"], "PROVED")
        self.assertEqual(forward["replay"], "ACCEPTED")
        self.assertEqual(forward["certificate"]["format"], "NativeRewrite/v1")
        pair = self.cli("prove", drop, "--equiv")
        self.checked(pair, "PROVED", "REFUTED")
        self.assertEqual(pair["status"], "REFUTED")
        self.assertEqual(pair["certificate"]["format"], "NativeEquivalence/v1")
        witness = pair["reverse"]["counterexample"]
        self.assertEqual(witness["witness"]["%x"], "ff")
        self.assertTrue(witness["observed"]["guard"])
        self.assertEqual(witness["observed"]["outputs"], [["00", "poison"]])

    @real_library_check
    def test_compositions(self):
        text = SWAP.replace("%x", "%alpha").replace("%y", "%beta").replace(
            "ret %r", "%z:_(i8) = G_ZEXT %r\n%v:_(i8) = G_XOR %z, i8 29\nret %r, %v")
        good = self.write("first", text)
        source, target = text.split("=>")
        bad = self.write("second", source + "=>" + target.replace("i8 29", "i8 31"))
        control = self.cli("prove", bad, "--equiv", "--explain")
        self.checked(control, "REFUTED", "REFUTED")
        self.assertEqual(control["status"], "REFUTED")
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
                # The messages of a failed attempt name a temporary file. Compare all other fields.
                tried = [x.pop("explain") for x in (dict(control[d]), dict(negative[d]))]
                self.assertEqual(*({k: v for k, v in x[d].items() if k != "explain"} for x in (control, negative)))
                self.assertEqual(positive[d]["explain"], [dict(stage="kernel", outcome="PROVED")])
                for (proof, kernel) in tried:
                    self.assertFalse(proof["refutation"])
                    self.assertTrue(proof["response"])
                    self.assertEqual(kernel, dict(stage="kernel", outcome="REFUTED"))
                proof = negative[d]["counterexample"]
                self.assertEqual(proof["output"], 1)
                self.assertTrue(proof["observed"]["guard"])
                first, second = proof["observed"]["outputs"]
                self.assertEqual(first[0], first[1])
                self.assertIn(first[0], ("0", "1"))
                constants = (29, 31) if d == "forward" else (31, 29)
                self.assertEqual(second, [f"{int(first[0]) ^ k:02x}" for k in constants])

    @real_library_check
    def test_guard_and_poison(self):
        text = """inputs %lhs:_(i13), %rhs:_(i13)
%a:_(i13) = G_MUL %lhs, i13 0
ret %a
=>
%b:_(i13) = G_MUL %rhs, i13 0
ret %b
"""
        guarded = text.replace("\n", "\npre %lhs defined\npre %rhs defined\n", 1)
        yes, no = self.cli("verify", self.write("guarded", guarded), self.write("free", text),
                           "--equiv", "--output", self.work/"out")["results"]
        self.checked(yes)
        self.checked(no, "REFUTED", "REFUTED")
        for d, poisoned in (("forward", "%rhs"), ("reverse", "%lhs")):
            self.assertEqual(yes[d]["assumptions"]["guard"],
                             ["and", ["defined", 13, 0], ["defined", 13, 1]])
            self.assertEqual(no[d]["counterexample"]["witness"][poisoned][0], "poison")
            self.assertEqual(no[d]["counterexample"]["observed"]["outputs"], [["0000", "poison"]])

    @real_library_check
    def test_predicates(self):
        renamed = SWAP.replace("ogt", "uge").replace("olt", "ule").replace("%y", "%rhs")
        bad = SWAP.replace("olt", "ole")
        paths = [self.write(str(i), t) for i, t in enumerate((renamed, bad))]
        yes, no = self.cli("verify", *paths, "--equiv", "--output", self.work/"out")["results"]
        self.checked(yes)
        self.checked(no, "REFUTED", "REFUTED")
        w = no["forward"]["counterexample"]
        self.assertEqual(w["output"], 0)
        self.assertEqual(w["witness"]["%x"], w["witness"]["%y"])
        self.assertEqual(w["observed"]["outputs"], [["0", "1"]])

    @real_library_check
    def test_envelope(self):
        path = EX/"scalable-gep.mir"
        out = self.work/"out"
        yes, no = self.cli("verify", path, EX/"drop-nuw.mir", "--equiv", "--output", out)["results"]
        self.checked(yes)
        self.checked(no, "PROVED", "REFUTED")
        self.assertEqual(no["status"], "REFUTED")
        self.assertEqual(no["reverse"]["counterexample"]["witness"]["%x"], "ff")
        original = json.loads((out/yes["certificate"]).read_bytes())
        self.assertEqual((original["format"], original["rewrite"]), ("NativeEquivalence/v1", path.read_text()))
        for d in ("forward", "reverse"):
            self.assertIn("collectAxioms", original[d]["claim"])
        self.assertEqual(original["forward"]["model"]["sources"]["GMIR.lean"],
                         hashlib.sha256((ROOT/"GMIR.lean").read_bytes()).hexdigest())
        self.assertNotEqual(original["reverse"]["binding"]["layout"]["scalable"], 8)
        for change in (lambda b: b.pop("reverse"),
                       lambda b: b.update(reverse=b["forward"]),
                       lambda b: b["reverse"]["result"].update(direction="new_refines_old"),
                       lambda b: b["forward"]["binding"]["dag"].update(guard=["defined", 32, 0]),
                       lambda b: b["reverse"]["binding"]["layout"].update(scalable=8),
                       lambda b: b["forward"].update(claim=b["forward"]["claim"].split("\nopen Lean")[0]),
                       lambda b: b["forward"]["model"]["sources"].update({"GMIR.lean": "changed"})):
            evidence = deepcopy(original)
            change(evidence)
            self.assertNotEqual(evidence, original)
            self.reject(evidence)
        evidence = json.loads((out/no["certificate"]).read_bytes())
        self.assertEqual(evidence["reverse"]["result"]["witness"][0], [255])
        evidence["reverse"]["result"]["witness"][0] = [0]
        self.reject(evidence)

    @real_library_check
    def test_partial_and_budget(self):
        text = (EX/"drop-nuw.mir").read_text().replace(
            "%r:", "%a:_(i8) = G_XOR %x, i8 42\n%r:").replace("G_ADD %x", "G_ADD %a")
        partial = self.write("partial", text)
        # test_signaling_nan of test_cli.py says why one direction has no verdict.
        unknown = self.write("unknown", (EX/"nan.mir").read_text())
        # One output depends on all five inputs, and each of them can be poison.
        large = self.write("large", SWAP.replace("\n", ", %a:_(i1), %b:_(i1), %c:_(i1)\n", 1).replace(
            "ret %r", "%s:_(i1) = G_XOR %r, %a\n%t:_(i1) = G_XOR %s, %b\n%u:_(i1) = G_XOR %t, %c\nret %u"))
        out = self.work/"out"
        changed = text.replace("ret %r", "%s:_(i8) = G_ADD %x, i8 1\nret %r, %s")
        refuted = self.write("refuted", changed.replace(
            "%s:_(i8) = G_ADD", "%s:_(i8) = nuw G_ADD").replace(
            "%s:_(i8) = nuw G_ADD", "%s:_(i8) = G_ADD", 1))
        gap, wide, ok, one, no = self.cli("verify", unknown, large, EX/"add-zero.mir", partial, refuted,
                                 "--equiv", "--explain", "--output", out)["results"]
        self.checked(no, "REFUTED", "REFUTED")
        self.assertEqual(no["status"], "REFUTED")
        self.checked(gap, "UNKNOWN", "REFUTED")
        self.assertEqual([x["refutation"] for x in gap["forward"]["explain"]], [False, True])
        self.assertIsNone(json.loads((out/gap["certificate"]).read_bytes())["forward"])
        self.checked(wide)
        self.checked(ok)
        self.checked(one, "PROVED", "REFUTED")
        self.assertEqual(one["status"], "REFUTED")
        self.checked(self.cli("replay", out/one["certificate"], "--rewrite", partial), "PROVED", "REFUTED")

    @real_library_check
    def test_matrix(self):
        paths, vectors = [], []
        for width in (16, 32, 64):
            for source, target in (("ogt", "olt"), ("oge", "ole")):
                ty = f"f{width}"
                scalar = SWAP.replace("f32", ty).replace("ogt", source).replace("olt", target)
                vector = scalar.replace(ty, f"<vscale x 4 x {ty}>").replace("i1", "<vscale x 4 x i1>")
                paths.append(self.write(source+ty, scalar))
                vectors.append(self.write("v"+source+ty, vector))
        rows = self.cli("verify", *paths, *vectors, "--equiv", "--output", self.work/"out")["results"]
        self.assertEqual(len(rows), 12)
        # docs/reference.md: the lanes of a scalable vector are integers or pointers.
        for row in rows[6:]:
            self.assertEqual(row["status"], "UNSUPPORTED")
            self.assertIn("non-pointwise or unmodeled scalable operation: G_FCMP", row["reason"])
        for row in rows[:6]:
            self.checked(row)
            self.assertEqual(row["status"], "PROVED")
            for d in ("forward", "reverse"):
                self.assertEqual(row[d]["assumptions"]["guard"], ["true"])

    @real_library_check
    def test_unavailable(self):
        bad = self.write("unsupported", (EX/"xor.mir").read_text().replace("G_XOR", "G_LOAD"))
        self.assertEqual(self.cli("prove", bad, "--equiv", "--explain", code=3)["status"], "UNSUPPORTED")
        result, = self.cli("verify", bad, "--equiv", "--explain", "--output", self.work/"out", code=3)["results"]
        self.assertEqual(result["status"], "UNSUPPORTED")
        self.assertEqual(result["explain"][0]["outcome"], "unavailable")
        self.assertEqual(self.cli("prove", self.write("broken", "missing"), "--equiv",
                                  code=2)["status"], "INVALID_INPUT")
        row = self.cli("prove", EX/"policy-wave.mir", "--equiv", code=3)
        self.checked(row, "PROVED", "UNSUPPORTED", directions=("forward", "reverse"))

    @real_library_check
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
        self.assertEqual(row["reverse"]["indices"], [0, 1])
        self.assertEqual(row["reverse"]["assumptions"]["inputs"], ["%x"])
        self.assertEqual(row["reverse"]["witness"], [["poison"], [[{"choice": 0}, 0], [{"choice": 0}, 1]]])
        self.checked(self.cli("replay", cert, "--rewrite", path), "PROVED", "REFUTED")

    def test_noisy_attempt_does_not_truncate_batch(self):
        import sys
        from unittest.mock import patch
        sys.path.insert(0, str(ROOT / "integration"))
        self.addCleanup(sys.path.pop, 0)
        import proof

        # Exceed Lean's default file-wide limit of 100 errors during the
        # first bitwise attempt. Both real proofs must still reach replay.
        path = self.write("swap", SWAP)
        items = [(s, *proof.read_rewrite(s)) for s in (SWAP, (EX/"add-zero.mir").read_text())]
        traces = [[], []]
        noisy = "example : False := by skip\n" * 101
        with patch.object(proof.bitwise, "theorem", return_value=noisy):
            results = proof.prove_batch(items, traces)
        self.assertIn(("bitwise", "open"), [(e["candidate"], e["outcome"]) for e in traces[0]])
        self.assertEqual(traces[0][-1]["candidate"], "semantics")
        jobs = [(package, original, None) for (_, package), original in
                zip(results, (path, EX/"add-zero.mir"), strict=True)]
        for row in proof.checked_results(jobs):
            self.assertEqual((row["status"], row["replay"]), ("PROVED", "ACCEPTED"))

    def test_search_failures(self):
        import sys
        from unittest.mock import patch
        sys.path.insert(0, str(ROOT / "integration"))
        self.addCleanup(sys.path.pop, 0)
        import proof

        def run(sources):
            if "slow" in sources:
                raise subprocess.TimeoutExpired("lean", 90)
            return [([s], None) for s in sources]

        with patch("proof.run_cases", side_effect=run):
            self.assertEqual(proof.bounded_cases(["a", "slow", "b"]),
                             [(["a"], None), ([], "time limit"), (["b"], None)])

        # Worker timeouts during direct lookup and symbolic lookup leave
        # later tactics available. A neighboring direct proof remains selected.
        texts = [(EX/name).read_text() for name in ("unknown.mir", "add-zero.mir")]
        items = [(s, *proof.read_rewrite(s)) for s in texts]
        traces = [[], []]
        timeout = subprocess.TimeoutExpired("worker", 15)
        with patch("proof.direct", side_effect=[timeout, proof.direct(*items[1][1:])]), patch("proof.specialize"):
            hits = proof.search(items, traces)
        self.assertEqual(set(hits), {1})
        with patch("proof.call", side_effect=timeout), patch("symbolic.refute_dag", side_effect=timeout):
            candidate = next(proof.candidates(*items[0][1:], resolved=hits, trace=traces[0]))
        self.assertEqual(candidate, {"bitwise": True})
        self.assertEqual([(e["candidate"], e["outcome"]) for e in traces[0]],
                         [("direct", "budget"), ("symbolic", "miss"), ("wordSym", "budget")])

        # A failed transitive audit on a successful tactic must be fatal.
        item = (SWAP, *proof.read_rewrite(SWAP))
        with patch("proof.AUDIT", proof.AUDIT.replace("``propext, ", "")):
            with self.assertRaisesRegex(RuntimeError, "unexpected axiom propext"):
                proof.prove_many([item])

        # Run Lean with a real, deliberately tiny budget for the speculative tactic. The strategy `float` also proves this
        # statement, so no strategy of a family runs here.
        tiny = proof.semantic_theorem(item[2]).replace("maxHeartbeats 400000", "maxHeartbeats 1")
        simple = (EX/"add-zero.mir").read_text()
        traces = [[], []]
        with patch("proof.semantic_theorem", return_value=tiny), patch("proof.family_tactics", return_value=()):
            gap, ok = proof.prove_many([item, (simple, *proof.read_rewrite(simple))], traces)
        self.assertIsNone(gap[1])
        self.assertEqual(traces[0][-1]["outcome"], "budget")
        self.assertEqual(ok[1]["body"]["status"], "PROVED")

    def test_export(self):
        path = self.write("swap", SWAP)
        source = subprocess.check_output([BIN, "export-lean", path], cwd=self.work, text=True)
        self.assertIn("G_FCMP:ogt", source)
        lean = self.write("Export.lean", source + "\nexample : rewrite.Valid := verified\n")
        checked = subprocess.check_output(["lake", "env", "lean", lean], cwd=ROOT, text=True)
        # The text audits its own axioms before it writes this line.
        self.assertIn("unless [``propext, ``Classical.choice, ``Quot.sound].contains ax", source)
        self.assertEqual(checked.splitlines(), ["KERNEL_CHECKED"])
