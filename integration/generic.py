"""Inventory the pure scalar DAG profile independently of any target or consumer."""
from collections import Counter
import hashlib
import json
import re
import subprocess

from catalog import bits
from worker import HEADER, ROOT, call, canonical, checked_registry, require

TABLE = "llvm/include/llvm/Target/GenericOpcodes.td"
DEFS = "llvm/include/llvm/Support/TargetOpcodes.def"


def inventory(llvm=None):
    data = (ROOT / "integration/opcodes.txt").read_bytes()
    require(hashlib.sha256(data).hexdigest() ==
            "950f9a992255d2550934b01ce8034ae45ba31ec6de62ce0f68dde29efa1d6643",
            "changed generic opcode snapshot")
    names = data.decode().splitlines()
    if llvm:
        for path, pattern in [(TABLE, r"^def (G_\w+)\s*:"),
                              (DEFS, r"^HANDLE_TARGET_OPCODE\((G_\w+)\)")]:
            text = subprocess.check_output(["git","-C",llvm,"show",HEADER["llvm"]+":"+path],
                                           text=True)
            require(sorted(re.findall(pattern, text, re.M)) == names, "opcode drift in " + path)
    return names


def operation(op, inputs, outputs, values, literals=()):
    args = [["in", i, w] for i, w in enumerate(inputs)]
    args.extend(["lit", w, bits(w, x)] for w, x in literals)
    refs = [["n", 0, i] for i in range(len(outputs))]
    dag = dict(inputs=inputs, guard=["true"], nodes=[[op, outputs, args]],
               outputs=[[ref, ref] for ref in refs])
    samples = [[["poison" if x is None else bits(w, x), bits(w, 0), bits(w, 0)]
                for x, w in zip(row, inputs, strict=True)] for row in values]
    return dict(dag=dag, samples=samples)


def probe_literals(op):
    if op in ("UBFX","SBFX"):
        return [(8,2),(8,3)]
    if op in ("SDIV","SREM","SDIVREM","UDIV","UREM","UDIVREM"):
        return [(8,3)]
    return []


def probes():
    # Each group uses one defined case and a poison first operand.
    for expected, names in [
        (7, "ADD XOR OR UADDSAT SADDSAT"), (3, "SUB USUBSAT SSUBSAT ABDS ABDU"),
        (10, "MUL CLMUL"), (0, "AND UMULH SMULH CLMULH CLMULR"),
        (5, "SMAX UMAX"), (2, "SMIN UMIN"), (3, "UAVGFLOOR SAVGFLOOR"),
        (4, "UAVGCEIL SAVGCEIL"), (20, "SHL USHLSAT SSHLSAT ROTL"),
        (1, "LSHR ASHR SCMP UCMP"), (65, "ROTR")]:
        for name in names.split():
            yield name, [8,8], [8], [5,2], [expected]
    for prefix in ("S","U"):
        for op, expected in [("ADD",7),("SUB",3),("MUL",10)]:
            yield prefix+op+"O", [8,8], [8,1], [5,2], [expected,0]
        for op, expected in [("ADD",8),("SUB",2)]:
            yield prefix+op+"E", [8,8,1], [8,1], [5,2,1], [expected,0]
        x, q, r = (249,254,255) if prefix == "S" else (7,2,1)
        yield prefix+"DIV", [8], [8], [x], [q]
        yield prefix+"REM", [8], [8], [x], [r]
        yield prefix+"DIVREM", [8], [8,8], [x], [q,r]
        yield prefix+"ITOFP", [8], [32], [1], [0x3f800000]
        yield "FPTO"+prefix+"I", [32], [32], [0x3f800000], [1]
    for op, expected in [("ABS",5),("BITREVERSE",160),("CTLZ",5),("CTLZ_ZERO_POISON",5),
                         ("CTTZ",0),("CTTZ_ZERO_POISON",0),("CTLS",4),("CTPOP",2),
                         ("SEXT_INREG:3",253)]:
        yield op, [8], [8], [5], [expected]
    yield "ZEXT", [8], [16], [255], [255]
    yield "SEXT", [8], [16], [255], [65535]
    yield "TRUNC", [16], [8], [257], [1]
    yield "BSWAP", [16], [16], [1], [256]
    yield "TRUNC_SSAT_S", [8], [4], [8], [7]
    yield "TRUNC_SSAT_U", [8], [4], [255], [0]
    yield "TRUNC_USAT_U", [8], [4], [255], [15]
    yield "EXTRACT:4", [16], [8], [0x1234], [0x23]
    yield "INSERT:4", [16,8], [16], [0xffff,0x12], [0xf12f]
    yield "MERGE_VALUES", [8,8,8], [24], [1,2,3], [0x030201]
    yield "SBFX", [8], [8], [0x10], [0xfc]
    yield "UBFX", [8], [8], [0x10], [4]
    yield "UNMERGE_VALUES", [16], [8,8], [513], [1,2]
    yield "ICMP:ult", [8,8], [1], [1,2], [1]
    yield "SELECT", [1,8,8], [8], [1,5,2], [5]
    yield "FSHL", [8,8,8], [8], [5,2,2], [20]
    yield "FSHR", [8,8,8], [8], [5,2,2], [64]
    yield "FPEXT", [16], [32], [0x3c00], [0x3f800000]
    yield "FPTRUNC", [64], [32], [0x3ff0000000000000], [0x3f800000]
    yield "FPTOSI_SAT", [32], [8], [0x7f800000], [127]
    yield "FPTOUI_SAT", [32], [8], [0x7f800000], [255]
    yield "FNEG", [32], [32], [0], [1<<31]
    yield "FABS", [32], [32], [1<<31], [0]
    yield "FCOPYSIGN", [32,32], [32], [0,1<<31], [1<<31]
    yield "FCMP:oeq", [32,32], [1], [0,1<<31], [1]
    yield "IS_FPCLASS:64", [32], [1], [0], [1]


def report():
    path = ROOT / ".build/generic.json"
    path.parent.mkdir(exist_ok=True)
    path.unlink(missing_ok=True)
    registry = checked_registry()
    occurrences = Counter()
    for key in registry:
        occurrences.update({n[0].partition(":")[0] for n in json.loads(key)["nodes"]})
    entries = {op:dict(registryStatements=occurrences[op], probe=None) for op in inventory()}
    cases = list(probes())
    jobs = []
    for name, ws, out, xs, _ in cases:
        literals = probe_literals(name)
        jobs.append(operation("G_"+name, ws, out, [xs, [None]+xs[1:]], literals))
    for case, job, result in zip(cases, jobs, call("evalBatch", jobs), strict=True):
        name, ws, out, xs, expected = case
        op = "G_" + name.partition(":")[0]
        want = [bits(w, x) for w,x in zip(out, expected, strict=True)]
        rows = [dict(guard=True, refines=True, outputs=[[x,x] for x in values])
                for values in (want, ["poison"]*len(out))]
        require(result == dict(rows=rows), f"{op} probe failed {result}")
        require(entries[op]["probe"] is None, "duplicate probe")
        entries[op]["probe"] = dict(op="G_"+name, inputs=ws, outputs=out, values=xs, expected=want,
                                    operands=job["dag"]["nodes"][0][2])
    require(all(entries[op]["probe"] for op in occurrences), "missing registry probe")
    path.write_bytes(canonical(dict(HEADER, registryStatements=len(registry), operators=entries)))
    print(f"{len(cases)}/{len(entries)} generic opcodes sampled in the scalar DAG, "
          f"{len(registry)} checked statements mentioning {len(occurrences)} opcodes")


if __name__ == "__main__":
    report()
