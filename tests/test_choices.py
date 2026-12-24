from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / ".consumer/tools/gisel-rule-synth"))
from girs import corpus, discover, smt, synth
sys.path.insert(0, str(ROOT / "integration"))
from choices import check_outputs, records

X = ("var", 0)
EXT = ("G_ANYEXT", 16, X)
ZERO = ("G_ZEXT", 16, X)
SWAP = ("G_TRUNC", 8, ("G_BSWAP", 16, EXT))
LIMIT = synth.SynthLimits(max_schedules=1)


class Choices(unittest.TestCase):
    def test_exact(self):
        be = smt.Z3Backend()
        for src, tgt in [(("G_XOR", 16, EXT, ("const", 16, 0x1200)), ZERO), (SWAP, X)]:
            sched = synth.schedules(src, tgt, (8,), LIMIT)
            self.assertEqual(synth.verify(sched, [()], be)[0], "valid")
            self.assertEqual(synth.verify(sched, [()], be, strong=True)[0], "invalid")
        broken = ("G_XOR", 16, EXT, ("const", 16, 0x1201))
        sched = synth.schedules(broken, ZERO, (8,), LIMIT)
        self.assertEqual(synth.verify(sched, [()], be)[0], "invalid")
        subprocess.run(["lake", "env", "lean", "integration/ChoiceProbe.lean"], cwd=ROOT, check=True)

    def test_residual(self):
        import z3

        x, h = z3.BitVecs("x h", 8)
        pool = z3.And(x == 17, x != 0)
        solver = z3.Solver()
        solver.add(pool)
        self.assertEqual(solver.check(), z3.sat)
        model = solver.model()
        miss = z3.And(pool, z3.ForAll([h], h != x))
        real = z3.And(pool, z3.ForAll([h], h + h != x))
        self.assertFalse(smt.confirms_counterexample(miss, model, 1000))
        self.assertFalse(smt.confirms_counterexample(real, model, 0))
        self.assertTrue(smt.confirms_counterexample(real, model, 1000))
        self.assertEqual(smt.Z3Backend().check(miss).status, "unsat")
        result = smt.Z3Backend().check(real, [x])
        self.assertEqual((result.status, result.model), ("sat", [17]))
        self.assertIn("forall", result.smt2)

    def test_nan_payload_roundtrip(self):
        src = ("G_FPTRUNC", 32, ("G_FPEXT", 64, X))
        sched = synth.schedules(src, X, (32,), LIMIT)
        self.assertEqual(synth.verify(sched, [()], smt.Z3Backend())[0], "valid")

    def test_extracted(self):
        for name in ("choices", "choices3", "shared3"):
            instances, _ = corpus.load([str(ROOT / ".build" / (name + ".jsonl"))])
            seen = set()
            for i in instances:
                if i.expr == ("G_XOR", 16, EXT, ("var", 1)):
                    tgt = ZERO
                elif i.expr == SWAP:
                    tgt = X
                else:
                    continue
                seen.add(tgt)
                be = smt.Z3Backend()
                self.assertEqual(discover.prove_concrete(i, tgt, be).status, "unsat")
                # The shared observer constrains the same ANYEXT. Match both
                # roots explicitly, then use the universal shared-fill theorem.
                check_outputs(records(ROOT / ".build" / (name + ".jsonl")),
                              "literal" if tgt == ZERO else "bswap", name == "shared3", False)
            self.assertEqual(seen, {ZERO} if name == "choices" else {ZERO, X})
