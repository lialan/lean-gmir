"""The bit permutations of the Lean evaluator against the results of a processor."""
import json
from pathlib import Path
import unittest


class Slices(unittest.TestCase):
    def test_bit_permutation_lean(self):
        from tests.test_worker import evaluations
        table = json.loads((Path(__file__).resolve().parent / "data/bit-permutation.json").read_text())
        for op in ("G_PEXT", "G_PDEP"):
            self.assertEqual(list(table[op]), ["1", "5", "8", "32", "64"])
            for size, stated in table[op].items():
                width = int(size)

                def word(x):
                    return x.zfill((width + 3) // 4)
                operands = [["in", i, width] for i in range(2)]
                ref = ["n", 0, 0]
                dag = dict(inputs=[width]*2, guard=["true"], nodes=[[op, [width], operands]], outputs=[[ref, ref]])
                rows = [[[word(x), word("0"), word("0")] for x in pair] for *pair, _ in stated]
                for pos in (0, 1):
                    poisoned = [arg[:] for arg in rows[-1]]
                    poisoned[pos][0] = "poison"
                    rows.append(poisoned)
                expected = [word(result) for *_, result in stated] + ["poison"] * 2
                with self.subTest(op=op, width=width):
                    for reply, want in zip(evaluations(dag, rows), expected, strict=True):
                        self.assertEqual(reply["outputs"], [[want, want]])


if __name__ == "__main__":
    unittest.main()
