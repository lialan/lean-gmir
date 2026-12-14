"""Compare the Lean evaluator to the pinned compiler's constant folds."""
from collections import defaultdict
import json
import subprocess

from applications import digest as file_digest
from catalog import bits
from coverage_report import OUT
from replay import sample
from worker import call, canonical, digest, exchange, identity, require, unique

OPS = {"G_" + op for op in """
    ADD SUB MUL AND OR XOR SHL LSHR ASHR TRUNC ZEXT SEXT SMIN SMAX UMIN UMAX
    UADDSAT SADDSAT USUBSAT SSUBSAT UMULH SMULH UAVGFLOOR UAVGCEIL SAVGFLOOR SAVGCEIL
    ABDS ABDU CLMUL CLMULH CLMULR ROTL ROTR SCMP UCMP USHLSAT SSHLSAT
    FCMP FNEG FABS FCOPYSIGN IS_FPCLASS
    ABS SITOFP UITOFP SEXT_INREG
""".split()}
OVERFLOW = {"G_" + s + op + "O" for s in "SU" for op in ("ADD", "SUB", "MUL")}
OPS.update(OVERFLOW)


def number(w, text):
    x = int(text, 16)
    require(0 <= x < 1 << w, "fold literal out of range")
    return x


ARITHMETIC = {"FADD","FSUB","FMUL","FDIV","FREM","FMA"}
STATUS = {"G_STRICT_" + n for n in ARITHMETIC}
PROBES = STATUS | {"G_" + n for n in ARITHMETIC} | {
    "G_FMAD","G_FLDEXP","G_STRICT_FLDEXP","G_STRICT_FCMP","G_STRICT_FCMPS"} | {"G_" + op for op in """
    ASSERT_ALIGN ASSERT_ZEXT ASSERT_SEXT BITREVERSE BSWAP CTLS CTLZ CTPOP CTTZ FSHL FSHR
    INSERT SADDE SBFX SDIV SREM SSUBE TRUNC_SSAT_S TRUNC_SSAT_U TRUNC_USAT_U UADDE UBFX UDIV UREM USUBE
    FMINNUM FMAXNUM FMINNUM_IEEE FMAXNUM_IEEE FMINIMUM FMAXIMUM FMINIMUMNUM FMAXIMUMNUM
    FPTOSI FPTOUI FPTOSI_SAT FPTOUI_SAT LLROUND LROUND INTRINSIC_LRINT INTRINSIC_LLRINT
    FPTRUNC FPEXT FCANONICALIZE FFLOOR FCEIL INTRINSIC_TRUNC FRINT FNEARBYINT
    INTRINSIC_ROUNDEVEN INTRINSIC_ROUND
""".split()}


def probe(name, rows):
    jobs = []
    for row in rows:
        operands = []
        for encoded in row["ops"]:
            w, x = encoded.split(":")
            operands.append([int(w),bits(int(w), number(int(w),x))])
        require(("rm" in row) == name.startswith("G_STRICT_") and
                ("status" in row) == (name in STATUS), "fold environment")
        jobs.append([name,row.get("rm",1),row["w"],row.get("pred",row.get("imm")),
                     row.get("res",0),operands])
    for i in range(0,len(jobs),4096):
        requests = [("evalFold",jobs[j:j+128]) for j in range(i,min(i+4096,len(jobs)),128)]
        results = (r for batch in exchange(requests) for r in batch)
        for row, got in zip(rows[i:i+4096],results,strict=True):
            w, expected = row["w"], row["out"]
            want = None if expected is None else bits(w,number(w,expected))
            require(type(got) is list and len(got) == 2 and got[0] == want and
                    ("status" not in row or got[1] == row["status"]),
                    f"{name} {row} evaluated to {got}")
    return len(rows)


def compare(name, rows):
    if name in PROBES:
        return probe(name, rows)
    if name not in OPS:
        return 0
    groups = defaultdict(list)
    for row in rows:
        args = [op.split(":") for op in row["ops"]]
        ws = tuple(int(w) for w, _ in args)
        w = row["w"]
        slot = row.get("res", 0)
        widths = [ws[0],1] if name in OVERFLOW else [w]
        require(0 <= slot < len(widths) and w == widths[slot], "fold result")
        op = name
        if name in ("G_SEXT_INREG", "G_IS_FPCLASS"):
            op += ":" + str(row["imm"])
        if name == "G_FCMP":
            op += ":" + row["pred"]
        groups[op,ws,tuple(widths),slot].append(row)

    checked = 0
    for (op,ws,widths,slot), cases in groups.items():
        args = [["in",i,w] for i,w in enumerate(ws)]
        ref = ["n",0,slot]
        dag = dict(inputs=ws, nodes=[[op,widths,args]], guard=["true"], outputs=[[ref,ref]])
        samples = [[sample(w, number(w, s.split(":")[1])) for w,s in zip(ws,row["ops"])]
                   for row in cases]
        result, = call("evalBatch", [dict(dag=dag,samples=samples)])
        for case, result_row in zip(cases,result["rows"],strict=True):
            w, expected = case["w"], case["out"]
            want = "poison" if expected is None else bits(w, number(w,expected))
            got = result_row["outputs"][0][0]
            require(got == want, f"{name} {case} evaluated to {got}")
            checked += 1
    return checked


def validate(counts):
    sampled = set()
    for name, row in counts.items():
        n = row["samples"]
        require(type(n) is int and n >= 0 and row["checked"] == n and
                row["statuses"] == (n if name in STATUS else 0), "fold coverage " + name)
        if n:
            sampled.add(name)
    total = sum(r["checked"] for r in counts.values())
    statuses = sum(r["statuses"] for r in counts.values())
    require(len(counts) == 189 and total == 150123 and statuses == 58320 and
            sampled == OPS | PROBES, "fold inventory")
    return total, statuses, sorted(counts.keys() - sampled)


def report():
    path = OUT / "folds.json"
    path.unlink(missing_ok=True)
    binary = OUT / "plugin/bin/llc"
    data = subprocess.check_output([binary, "-mtriple=amdgcn-amd-amdhsa", "-x", "mir",
        "-run-pass=gisel-egraph-combiner", "-gisel-egraph-print-ops",
        "-gisel-egraph-print-op-samples", "-o", "/dev/null", "-"],
        input=b"---\nname: f\nbody: |\n  bb.0:\n...\n", timeout=30)
    table = json.loads(data, object_pairs_hook=unique)
    require(table['version'] == 1, 'fold version')
    counts = {}
    for entry in table["operators"]:
        name = entry["name"]
        rows = entry.get("samples", [])
        require(name not in counts, "duplicate operator")
        counts[name] = dict(samples=len(rows), checked=compare(name, rows),
                            statuses=sum("status" in r for r in rows) if name in STATUS else 0)
    checked, _, _ = validate(counts)
    path.write_bytes(canonical(dict(checker=identity(), compiler=file_digest(binary),
                                    dump=digest(table), counts=counts)))
    print("compiler folds", checked, "/", 150123, "samples across", len(OPS | PROBES), "operators")


if __name__ == "__main__":
    report()
