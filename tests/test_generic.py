from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from catalog import bits
from worker import call, issue, replay


def operation(op, inputs, outputs, values):
    args = [["in", i, w] for i, w in enumerate(inputs)]
    refs = [["n", 0, i] for i in range(len(outputs))]
    dag = dict(inputs=inputs, guard=["true"], nodes=[[op, outputs, args]],
               outputs=[[ref, ref] for ref in refs])
    samples = [[["poison" if x is None else bits(w, x), bits(w, 0), bits(w, 0)]
                for x, w in zip(row, inputs, strict=True)] for row in values]
    return dict(dag=dag, samples=samples)


def evaluate(*args):
    result, = call("evalBatch", [operation(*args)])
    return [[pair[0] for pair in row["outputs"]] for row in result["rows"]]


class GenericIntegers(unittest.TestCase):
    def test_carry(self):
        for w in (1, 2, 3, 4):
            mod = 1 << w
            for signed, sub in product((True, False), repeat=2):
                op = "G_" + ("S" if signed else "U") + ("SUBE" if sub else "ADDE")
                lo = -mod // 2 if signed else 0
                domain = range(lo, lo + mod)
                values = list(product(domain, domain, (0, 1)))
                for i in range(0, len(values), 256):
                    chunk = values[i:i+256]
                    rows = evaluate(op, [w, w, 1], [w, 1], chunk)
                    for (a, b, c), row in zip(chunk, rows, strict=True):
                        exact = a - b - c if sub else a + b + c
                        self.assertEqual(row, [bits(w, exact), str(int(exact not in domain))],
                                         (op, w, a, b, c))
                rows = evaluate(op, [w, w, 1], [w, 1], [(None, 0, 1), (1, None, 0), (0, 1, None)])
                self.assertEqual(rows, [["poison", "poison"]] * 3)

    def test_counts(self):
        values = [(i,) for i in range(256)]
        for op in ("CTLZ", "CTTZ", "CTPOP", "CTLS", "CTLZ_ZERO_POISON", "CTTZ_ZERO_POISON"):
            rows = evaluate("G_" + op, [8], [4], values)
            for i, row in enumerate(rows):
                count = dict(CTLZ=8-i.bit_length(), CTTZ=(i & -i).bit_length()-1 if i else 8,
                             CTPOP=i.bit_count(), CTLS=7-min(i, 255-i).bit_length())
                expected = "poison" if i == 0 and op.endswith("POISON") else bits(4, count[op.partition("_")[0]])
                self.assertEqual(row, [expected], (op, i))

    def test_zero_direction(self):
        for op in ("G_CTLZ", "G_CTTZ"):
            job = operation(op+"_ZERO_POISON", [8], [8], [(0,), (1,), (None,)])
            dag = job["dag"]
            dag["nodes"].append([op, [8], [["in", 0, 8]]])
            dag["outputs"][0][1] = ["n", 1, 0]
            cert, = replay([job], issue([job]))
            self.assertEqual(cert["status"], "proved")
            dag["nodes"].reverse()
            cert, = replay([job], issue([job]))
            self.assertEqual(cert["status"], "refuted")
            self.assertEqual(cert["observed"]["outputs"], [["08", "poison"]])

    def test_bit_order(self):
        for name, out in (("G_BITREVERSE", "2c48"), ("G_BSWAP", "3412")):
            self.assertEqual(evaluate(name, [16], [16], [(0x1234,), (None,)]), [[out], ["poison"]])
        # Reducing 256 modulo 7 before narrowing to 7 bits gives 4, not 0.
        for op in ("G_FSHL", "G_FSHR"):
            shifts = [0, 1, 6, 7, 8, 256, 65535]
            rows = evaluate(op, [7, 7, 16], [7], [(37, 91, i) for i in shifts] + [(37, 91, None)])
            for i, row in zip(shifts, rows[:-1], strict=True):
                offset = 7 - i % 7 if op == "G_FSHL" else i % 7
                self.assertEqual(row, [bits(7, ((37 << 7) | 91) >> offset)])
            self.assertEqual(rows[-1], ["poison"])

    def test_mixed_binary(self):
        for op, expected in (("G_SCMP", ["3","0","1"]), ("G_UCMP", ["1","0","3"])):
            rows = evaluate(op, [8, 8], [2], [(255, 0), (0, 0), (0, 255), (None, 1)])
            self.assertEqual(rows, [[x] for x in expected + ["poison"]])
        for op, expected in (("G_ROTL", "10"), ("G_ROTR", "08")):
            self.assertEqual(evaluate(op, [7, 16], [7], [(1, 256)]), [[expected]])
        for op, expected in (("G_USHLSAT", "ff"), ("G_SSHLSAT", "80")):
            rows = evaluate(op, [8, 16], [8], [(0x80, i) for i in (0, 1, 8, 256, None)])
            self.assertEqual(rows, [["80"], [expected], ["poison"], ["poison"], ["poison"]])

    def test_rejected_shapes(self):
        jobs = [operation(op, ws, out, []) for op, ws, out in (
            ("G_SCMP", [8, 8], [1]), ("G_UCMP", [8, 4], [2]),
            ("G_BSWAP", [24], [24]), ("G_BITREVERSE", [8], [16]), ("G_CTLZ", [8], [3]),
            ("G_FSHL", [8, 16, 8], [8]), ("G_SADDE", [8, 8, 1], [8]),
            ("G_USUBE", [8, 8, 8], [8, 1]), ("G_SSUBE", [8, 8, 1], [8, 8]))]
        self.assertTrue(all("diagnostic" in r for r in call("evalBatch", jobs)))
