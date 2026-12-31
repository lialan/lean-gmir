"""Small adversarial fixtures for history, compiler diagnostics and typed slices."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from families.arithmetic import masked_bits


class Slices(unittest.TestCase):
    def test_bit_permutation_lean(self):
        from tests.test_worker import evaluations
        patterns = (0, 1, 0x8000000080000081, 0xAAAAAAAAAAAAAAAA, 0xCCCCCCCCCCCCCCCC,
                    0x0123456789ABCDEF, 2**64 - 1)
        for width in (1, 5, 8, 32, 64):
            mask = 2**width - 1
            def word(x):
                return f"{x & mask:0{(width+3)//4}x}"
            for deposit, op in enumerate(("G_PEXT", "G_PDEP")):
                operands = [["in", i, width] for i in range(2)]
                ref = ["n", 0, 0]
                dag = dict(inputs=[width]*2, guard=["true"], nodes=[[op, [width], operands]], outputs=[[ref, ref]])
                pairs = [(a & mask, b & mask) for a in patterns for b in patterns]
                rows = [[[word(x), word(0), word(0)] for x in pair] for pair in pairs]
                for pos in (0, 1):
                    sample = [arg[:] for arg in rows[-1]]
                    sample[pos][0] = "poison"
                    rows.append(sample)
                expected = [word(masked_bits(a, b, deposit)) for a, b in pairs] + ["poison"] * 2
                for reply, want in zip(evaluations(dag, rows), expected, strict=True):
                    self.assertEqual(reply["outputs"], [[want, want]])
