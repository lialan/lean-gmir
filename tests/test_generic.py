from functools import cache
import re
import subprocess
from pathlib import Path
import unittest

if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

from test_worker import call, check_jobs
from generic_cases import bits, operation


def evaluate(*args):
    result, = check_jobs([operation(*args)])
    return [[pair[0] for pair in row["outputs"]] for row in result["rows"]]


def check_domains(source, output):
    names = re.findall(r"^#print axioms (\S+)$", source, re.M)
    rows = re.findall(r"^'(?:GMIR|CompleteDomains)\.([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", output, re.M)
    if len(set(names)) < 29 or names != [name for name, _ in rows]:
        raise AssertionError("Incomplete axiom audit of CompleteDomains.lean")
    for name, deps in rows:
        extra = {x.strip() for x in deps.split(",") if x.strip()} - {"propext", "Classical.choice", "Quot.sound"}
        if extra:
            raise AssertionError(f"{name} depends on {extra}")


@cache
def complete_domains():
    path = Path("tests/CompleteDomains.lean")
    result = subprocess.run(["lake", "env", "lean", path], stdout=subprocess.PIPE, text=True, check=True)
    if "sorryAx" in result.stdout:
        raise AssertionError("CompleteDomains.lean depends on sorryAx")
    check_domains(path.read_text(), result.stdout)
    return result.stdout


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
        checks = ["import GMIR.Region", "open GMIR", "set_option maxHeartbeats 4000000"]
        for w in (1,2,3,4,5):
            checks.append(f"""
example : ∀ (a b : BitVec {w}), b ≠ 0 → ¬(a.toInt = -{1 << (w-1)} ∧ b.toInt = -1) →
    let q := a.toInt.tdiv b.toInt
    divRem true a b = (BitVec.ofInt {w} q, BitVec.ofInt {w} (a.toInt - q * b.toInt)) := by
  decide +kernel
example : ∀ (a b : BitVec {w}), b ≠ 0 →
    let q := a.toNat / b.toNat
    divRem false a b = (BitVec.ofNat {w} q, BitVec.ofNat {w} (a.toNat - q * b.toNat)) := by
  decide +kernel
""")
        subprocess.run(["lake", "env", "lean", "--stdin"], input="\n".join(checks), text=True, check=True)
        # Check both result projections and poison propagation in the decoder.
        for prefix, result in [("G_S", ["e","f"]), ("G_U", ["3","0"])]:
            for op,start,end in [("DIVREM",0,2),("DIV",0,1),("REM",1,2)]:
                got = evaluate(prefix+op,[4],[4]*(end-start),[(9,),(None,)],[(4,3)])
                self.assertEqual(got, [result[start:end], ["poison"] * (end-start)])

    def test_literal_division(self):
        for op in ("G_SDIV","G_SREM","G_SDIVREM"):
            widths = [1,1] if op.endswith("DIVREM") else [1]
            self.assertEqual(evaluate(op,[],widths,[()],[(1,0),(1,1)]), [["0"]*len(widths)])
            for x,d in [(1,1),(0,0),(1,0)]:
                job = operation(op,[],widths,[()],[(1,x),(1,d)])
                self.assertEqual(check_jobs([job])[0]["diagnostic"],"unsupported")

    def test_literal_count(self):
        for op, fits, over in [("G_CTLZ",0x40,0x20),("G_CTTZ",2,4),
                               ("G_CTLS",0x20,0x10),("G_CTPOP",1,3)]:
            self.assertEqual(evaluate(op,[],[1],[()],[(8,fits)]), [["1"]])
            job = operation(op,[],[1],[()],[(8,over)])
            self.assertIn("diagnostic",check_jobs([job])[0])
            requests = [[op,1,1,None,0,[[8,bits(8,x)]]] for x in (fits,over)]
            self.assertEqual(call("evalFold",requests), [["1",0],[None,0]])

    def test_carry(self):
        # Quantification over BitVec gives the kernel the complete domain.
        checks = ["import GMIR.BitOps", "open GMIR", "set_option maxHeartbeats 4000000"]
        for w in (1, 2, 3, 4):
            for kind in ("sadd", "ssub", "uadd", "usub"):
                signed = kind.startswith("s")
                lo = -(1 << (w-1)) if signed else 0
                hi = lo + (1 << w)
                read = "toInt" if signed else "toNat"
                op = "-" if kind.endswith("sub") else "+"
                checks.append(f"""
example : ∀ (a b : BitVec {w}) (c : BitVec 1),
    let n : Int := (a.{read} : Int) {op} ((b.{read} : Int) + c.toNat)
    Carry.eval .{kind} (.val a) (.val b) (.val c) =
      (.val (BitVec.ofInt {w} n), .val (BitVec.ofBool (decide (n < {lo} ∨ n ≥ {hi})))) := by
  decide +kernel
""")
                rows = evaluate("G_" + kind.upper() + "E", [w, w, 1], [w, 1],
                                [(None, 0, 1), (1, None, 0), (0, 1, None)])
                self.assertEqual(rows, [["poison", "poison"]] * 3)
        subprocess.run(["lake", "env", "lean", "--stdin"], input="\n".join(checks), text=True, check=True)

    def test_counts(self):
        complete_domains()

    @real_library_check
    def test_domain_audit_rejects_missing_or_untrusted_dependencies(self):
        source = Path("tests/CompleteDomains.lean").read_text()
        output = complete_domains()
        with self.assertRaisesRegex(AssertionError, "sorryAx"):
            check_domains(source, output.replace("propext", "sorryAx", 1))
        with self.assertRaisesRegex(AssertionError, "Incomplete"):
            check_domains(source, output.replace("'CompleteDomains.counts'", "'missing'", 1))

    def test_zero_direction(self):
        for op in ("G_CTLZ", "G_CTTZ"):
            job = operation(op+"_ZERO_POISON", [8], [8], [(0,)])
            dag = job["dag"]
            dag["nodes"].append([op, [8], [["in", 0, 8]]])
            dag["outputs"][0][1] = ["n", 1, 0]
            unconditional = dict(dag=dag)
            cert, = call("verifyBatch", [unconditional])
            self.assertEqual(cert["status"], "proved")
            dag["nodes"].reverse()
            job = dict(dag=dag, witness=job["samples"][0])
            cert, = call("checkWitness", [job])
            self.assertEqual(cert["status"], "refuted")
            self.assertEqual(cert["observed"]["outputs"], [["08", "poison"]])

    def test_bit_order(self):
        for name, out in (("G_BITREVERSE", "2c48"), ("G_BSWAP", "3412")):
            self.assertEqual(evaluate(name, [16], [16], [(0x1234,), (None,)]), [[out], ["poison"]])
        # Reducing 256 modulo 7 before narrowing to 7 bits gives 4, not 0.
        for op, results in (("G_FSHL", ["25", "4b", "6d", "25", "4b", "5b", "4b"]),
                            ("G_FSHR", ["5b", "6d", "4b", "5b", "6d", "2d", "6d"])):
            shifts = [0, 1, 6, 7, 8, 256, 65535]
            rows = evaluate(op, [7, 7, 16], [7], [(37, 91, i) for i in shifts] + [(37, 91, None)])
            self.assertEqual(rows, [[x] for x in results + ["poison"]])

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
        complete_domains()

    def test_fields(self):
        for i, (field, cleared, placed) in enumerate(zip(
                ["5", "2", "5", "2", "1", "4"], ["f8", "f1", "e3", "c7", "8f", "1f"],
                ["05", "0a", "14", "28", "50", "a0"], strict=True)):
            self.assertEqual(evaluate(f"G_EXTRACT:{i}", [8], [3], [(0x95,)]), [[field]])
            rows = evaluate(f"G_INSERT:{i}", [8,3], [8], [(0xff, 0), (0, 5), (0, None)])
            self.assertEqual(rows, [[cleared], [placed], ["poison"]])
        complete_domains()
        # The first part is the low part. The parts are 0, 1, 2 and so on, with three bits each.
        for count, whole in {
            2: "08",
            3: "088",
            4: "688",
            5: "4688",
            6: "2c688",
            7: "1ac688",
            8: "fac688",
        }.items():
            parts = tuple(range(count))
            rows = evaluate("G_MERGE_VALUES", [3]*count, [3*count], [parts, parts[:-1]+(None,)])
            self.assertEqual(rows, [[whole], ["poison"]])
        # A statement has at most 16 inputs, so the other pieces are literals here.
        for count, whole in {
            9: "0fac68d",
            12: "688fac68d",
            16: "fac688fac68d",
            32: "fac688fac688fac688fac68d",
            64: "fac688fac688fac688fac688fac688fac688fac688fac68d",
        }.items():
            rest = [(3, i % 8) for i in range(1, count)]
            rows = evaluate("G_MERGE_VALUES", [3], [3*count], [(5,), (None,)], rest)
            self.assertEqual(rows, [[whole], ["poison"]])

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
            for k, result in zip(places, check_jobs([merge(count, k) for k in places]), strict=True):
                got = [[pair[0] for pair in row["outputs"]] for row in result["rows"]]
                self.assertEqual(got, [[bits(count, 1 << k)], [bits(count, ~(1 << k))], ["poison"], ["poison"]], (count, k))
        for count in (1, 65):
            result, = check_jobs([merge(count, 0)])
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
        self.assertTrue(all("diagnostic" in r for r in check_jobs(jobs)))
