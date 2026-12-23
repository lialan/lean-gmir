from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from catalog import bits
from worker import call, issue, replay
from generic import operation


def evaluate(*args):
    result, = call("evalBatch", [operation(*args)])
    return [[pair[0] for pair in row["outputs"]] for row in result["rows"]]


class GenericIntegers(unittest.TestCase):
    def test_fp_conversions(self):
        values = [(x,) for x in (0x7fc00001,0xff800000,0x7f800000,0xbff00000,0x3ff00000,None)]
        for op, expected in [("G_FPTOSI_SAT",["00","80","7f","ff","01","poison"]),
                             ("G_FPTOUI_SAT",["00","00","ff","00","01","poison"])]:
            self.assertEqual(evaluate(op,[32],[8],values), [[x] for x in expected])
        # Ties at 1 and its successor round to the even binary16 mantissa.
        values = [(x,) for x in (0x3f801000,0x3f803000,0x80000000,0x7f800001,None)]
        self.assertEqual(evaluate("G_FPTRUNC",[32],[16],values),
                         [["3c00"],["3c02"],["8000"],["7e00"],["poison"]])
        self.assertEqual(evaluate("G_FPEXT",[16],[32],[(1,),(0x8000,),(0x7c05,),(None,)]),
                         [["33800000"],["80000000"],["7fc0a000"],["poison"]])

    def test_truncate_toward_zero(self):
        values = [(x,) for x in (0xbc00,0xb800,0x57ff,0x5800,0x5bff,0x5c00,0x7c00,0x7e01,None)]
        for op, head in [("G_FPTOSI",["ff","00","7f","poison","poison"]),
                         ("G_FPTOUI",["poison","00","7f","80","ff"])]:
            self.assertEqual(evaluate(op,[16],[8],values), [[x] for x in head + ["poison"]*4])
        values = [(x,) for x in (0xc3e0000000000000,0x43e0000000000000,0x43f0000000000000)]
        self.assertEqual(evaluate("G_FPTOSI",[64],[64],values),
                         [["8000000000000000"],["poison"],["poison"]])
        self.assertEqual(evaluate("G_FPTOUI",[64],[64],values),
                         [["poison"],["8000000000000000"],["poison"]])

    def test_division(self):
        for w in (1,2,3,4):
            for signed in (True,False):
                prefix = "G_S" if signed else "G_U"
                lo = -(1 << (w-1)) if signed else 0
                domain = range(lo,lo+(1<<w))
                for d in domain:
                    if d in (0,-1):
                        continue
                    expected = []
                    for x in domain:
                        q = abs(x)//abs(d)
                        if (x < 0) != (d < 0):
                            q = -q
                        expected.append([bits(w,q),bits(w,x-q*d)])
                    expected.append(["poison","poison"])
                    values = [(i,) for i in domain] + [(None,)]
                    for op,start,end in [("DIVREM",0,2),("DIV",0,1),("REM",1,2)]:
                        got = evaluate(prefix+op,[w],[w]*(end-start),values,[(w,d)])
                        self.assertEqual(got,[row[start:end] for row in expected],(op,w,d))

    def test_literal_division(self):
        for op in ("G_SDIV","G_SREM","G_SDIVREM"):
            widths = [1,1] if op.endswith("DIVREM") else [1]
            self.assertEqual(evaluate(op,[],widths,[()],[(1,0),(1,1)]), [["0"]*len(widths)])
            for x,d in [(1,1),(0,0),(1,0)]:
                job = operation(op,[],widths,[()],[(1,x),(1,d)])
                self.assertEqual(call("evalBatch",[job])[0]["diagnostic"],"unsupported")

    def test_literal_count(self):
        for op, fits, over in [("G_CTLZ",0x40,0x20),("G_CTTZ",2,4),
                               ("G_CTLS",0x20,0x10),("G_CTPOP",1,3)]:
            self.assertEqual(evaluate(op,[],[1],[()],[(8,fits)]), [["1"]])
            job = operation(op,[],[1],[()],[(8,over)])
            self.assertIn("diagnostic",call("evalBatch",[job])[0])
            requests = [[op,1,1,None,0,[[8,bits(8,x)]]] for x in (fits,over)]
            self.assertEqual(call("evalFold",requests), [["1",0],[None,0]])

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

    def test_saturating_trunc(self):
        domain = [(i,) for i in range(-128, 128)]
        for op, low, high in (("SSAT_S", -8, 7), ("SSAT_U", 0, 15), ("USAT_U", 0, 15)):
            rows = evaluate("G_TRUNC_"+op, [8], [4], domain)
            for (x,), row in zip(domain, rows, strict=True):
                value = x % 256 if op == "USAT_U" else x
                self.assertEqual(row, [bits(4, min(high, max(low, value)))])

    def test_fields(self):
        for i in range(6):
            self.assertEqual(evaluate(f"G_EXTRACT:{i}", [8], [3], [(0x95,)]),
                             [[bits(3, 0x95 >> i)]])
            rows = evaluate(f"G_INSERT:{i}", [8,3], [8], [(0xff, 0), (0, 5), (0, None)])
            self.assertEqual(rows, [[bits(8, 255 ^ (7 << i))], [bits(8, 5 << i)], ["poison"]])
            for op in ("G_SBFX", "G_UBFX"):
                rows = evaluate(op, [8], [8], [(x,) for x in range(256)], [(16, i), (16, 3)])
                for x, row in enumerate(rows):
                    field = (x >> i) & 7
                    if op == "G_SBFX" and field >= 4:
                        field -= 8
                    self.assertEqual(row, [bits(8, field)])
        for count in range(2, 9):
            parts = tuple(range(count))
            rows = evaluate("G_MERGE_VALUES", [3]*count, [3*count], [parts, parts[:-1]+(None,)])
            self.assertEqual(rows, [[bits(3*count, sum(i << (3*i) for i in parts))], ["poison"]])
        # A statement has at most 16 inputs, so the other pieces are literals here.
        for count in (9, 12, 16, 32, 64):
            rest = [(3, i % 8) for i in range(1, count)]
            rows = evaluate("G_MERGE_VALUES", [3], [3*count], [(5,), (None,)], rest)
            self.assertEqual(rows, [[bits(3*count, sum(x << (3*i) for i, x in enumerate([5, *(x for _, x in rest)])))],
                                    ["poison"]])

    def test_wide_merge(self):
        """A merge has 2 to 64 parts (`family.PARTS`). A request has at most 16 inputs, so the parts read two inputs."""
        def merge(count, k):
            job = operation("G_MERGE_VALUES", [1, 1], [count], [(1, 0), (0, 1), (None, 0), (0, None)])
            node, = job["dag"]["nodes"]
            one, other = node[2]
            node[2] = [one if i == k else other for i in range(count)]
            return job
        for count in (2, 8, 9, 12, 16, 63, 64):
            places = sorted({0, 1, count // 2, count - 1})
            for k, result in zip(places, call("evalBatch", [merge(count, k) for k in places]), strict=True):
                got = [[pair[0] for pair in row["outputs"]] for row in result["rows"]]
                self.assertEqual(got, [[bits(count, 1 << k)], [bits(count, ~(1 << k))], ["poison"], ["poison"]], (count, k))
        for count in (1, 65):
            result, = call("evalBatch", [merge(count, 0)])
            self.assertIn("diagnostic", result, count)

    def test_fields_from_registers(self):
        """The offset and the size are operands. Each pair outside the range, and each poison operand, gives poison."""
        inside = [(2, 4), (0, 8), (7, 1)]
        outside = [(0, 0), (8, 1), (5, 4), (255, 2), (None, 1), (1, None)]
        for op, values in (("G_UBFX", ["0d", "b6", "01"]), ("G_SBFX", ["fd", "b6", "ff"])):
            rows = evaluate(op, [8, 8, 8], [8], [(0xb6, *x) for x in inside + outside] + [(None, 1, 1)])
            self.assertEqual(rows, [[x] for x in values + ["poison"] * (len(outside) + 1)])

    def test_rejected_shapes(self):
        jobs = [operation(op, ws, out, []) for op, ws, out in (
            ("G_MERGE_VALUES", [4, 8], [16]), ("G_MERGE_VALUES", [4, 4], [16]),
            ("G_MERGE_VALUES", [4], [4]), ("G_MERGE_VALUES", [1]*9, [10]),
            ("G_EXTRACT:5", [8], [4]), ("G_INSERT:5", [8, 4], [8]),
            ("G_INSERT:-1", [8, 4], [8]), ("G_EXTRACT:01", [8], [4]),
            ("G_TRUNC_SSAT_U", [8], [8]), ("G_TRUNC_USAT_U", [8], [16]),
            ("G_SBFX", [8, 8, 4], [8]), ("G_SCMP", [8, 8], [1]), ("G_UCMP", [8, 4], [2]),
            ("G_BSWAP", [24], [24]), ("G_BITREVERSE", [8], [16]), ("G_CTLZ", [8], [3]),
            ("G_FSHL", [8, 16, 8], [8]), ("G_SADDE", [8, 8, 1], [8]),
            ("G_USUBE", [8, 8, 8], [8, 1]), ("G_SSUBE", [8, 8, 1], [8, 8]))]
        jobs.extend(operation("G_UBFX", [8], [8], [], literals) for literals in
                    ([(8, 0), (8, 0)], [(8, 7), (8, 2)], [(8, 0), (16, 1)]))
        jobs.append(operation("G_MERGE_VALUES", [1], [65], [], [(1, 0)]*64))
        self.assertTrue(all("diagnostic" in r for r in call("evalBatch", jobs)))
