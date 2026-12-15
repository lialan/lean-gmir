"""Offline constant results from whole AMDGPU regions."""
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from applications import BASELINE, OUT, digest as file_digest
from candidates import proof_identity, prove_chunk
from catalog import literal
from instances import check_frame
from materialize import TRIPLE, frame
from worker import canonical, digest, require, unique


FOLD_PROVER = Path(__file__).with_name("EGraphFold.lean")


def cases():
    operands = """    %a:_(s32) = G_CONSTANT i32 -3
    %b:_(s32) = G_CONSTANT i32 4
"""
    a, b = literal(32,-3), literal(32,4)
    c = ["n",0,0]
    for pred in ("eq","ne","ult","ule","ugt","uge","slt","sle","sgt","sge"):
        body = operands + f"""    %c:_(s1) = G_ICMP intpred({pred}), %a(s32), %b
    %d:_(s32) = G_SELECT %c(s1), %a, %b
"""
        yield "compare_"+pred, body, [["G_ICMP:"+pred,[1],[a,b]],["G_SELECT",[32],[c,a,b]]]
    for offset in (1,8,17,31):
        body = operands + f"""    %c:_(s64) = G_MERGE_VALUES %a(s32), %b(s32)
    %d:_(s32) = G_EXTRACT %c(s64), {offset}
"""
        yield f"parts_{offset}", body, [["G_MERGE_VALUES",[64],[a,b]],["G_EXTRACT:"+str(offset),[32],[c]]]
    body = """    %a:_(s64) = G_CONSTANT i64 123456789012
    %b:_(s32), %c:_(s32) = G_UNMERGE_VALUES %a(s64)
    %d:_(s32) = G_SUB %b, %c
"""
    yield "split", body, [["G_UNMERGE_VALUES",[32,32],[literal(64,123456789012)]],
                          ["G_SUB",[32],[c,["n",0,1]]]]

    # The overflow bit is also observed after zero extension. For the
    # shared case both external roots materialize the same constant.
    for op, boundary in [("UADDO",-3), ("SADDO",2147483647), ("USUBO",2),
                  ("SSUBO",-2147483648), ("UMULO",-3), ("SMULO",2147483647)]:
        variants = [("overflow",boundary,5), ("clear",12,5)]
        if op == "UADDO":
            variants.append(("shared",-3,4))
        for suffix, x, y in variants:
            body = f"""    %a:_(s32) = G_CONSTANT i32 {x}
    %b:_(s32) = G_CONSTANT i32 {y}
    %c:_(s32), %d:_(s1) = G_{op} %a, %b
    %e:_(s32) = G_ZEXT %d(s1)
"""
            yield op.lower()+"_"+suffix, body, [
                ["G_"+op,[32,1],[literal(32,x),literal(32,y)]],
                ["G_ZEXT",[32],[["n",0,1]]]]

    # Only the incoming bit changes the overflow or borrow at these boundaries.
    for op, x in [("UADDE",-6), ("SADDE",2147483642), ("USUBE",5), ("SSUBE",-2147483643)]:
        for bit in (0,1):
            body = f"""    %a:_(s32) = G_CONSTANT i32 {x}
    %b:_(s32) = G_CONSTANT i32 5
    %carry:_(s1) = G_CONSTANT i1 {str(bool(bit)).lower()}
    %c:_(s32), %d:_(s1) = G_{op} %a, %b, %carry
    %e:_(s32) = G_ZEXT %d(s1)
"""
            yield f"{op.lower()}_{bit}", body, [
                ["G_"+op,[32,1],[literal(32,x),literal(32,5),literal(1,bit)]],
                ["G_ZEXT",[32],[["n",0,1]]]]

    yield from scalar_cases()
    body = """    %a:_(s8) = G_CONSTANT i8 11
    %b:_(s8) = G_CONSTANT i8 22
    %e:_(s8) = G_CONSTANT i8 33
    %c:_(s24) = G_MERGE_VALUES %a(s8), %b(s8), %e(s8)
    %d:_(s32) = G_ZEXT %c(s24)
"""
    yield "merge3", body, [["G_MERGE_VALUES",[24],[literal(8,x) for x in (11,22,33)]],
                           ["G_ZEXT",[32],[c]]]


def scalar_cases():
    # Spell out the expected operand types as printed by the MIR round trip.
    def single(op, args, uses, imm=None):
        source = "".join(f"    %{k}:_(s{w}) = G_CONSTANT i{w} {x}\n"
                         for k,(w,x) in zip("abce",args))
        name = "G_" + op
        source += f"    %d:_(s32) = {name} {uses}"
        if imm is not None:
            source += f", {imm}"
            name += f":{imm}"
        return op.lower(), source+"\n", [[name,[32],[literal(w,x) for w,x in args]]]

    a, b, c = (32,-19088744), (32,5), (32,9)
    for names, uses, args in [
        ("ABS BSWAP BITREVERSE", "%a", [a]),
        ("CTPOP CTLZ CTTZ CTLS", "%a(s32)", [a]),
        ("""ADD SUB MUL AND OR XOR UDIV SDIV UREM SREM SMIN SMAX UMIN UMAX ABDS ABDU
            UAVGFLOOR UAVGCEIL SAVGFLOOR SAVGCEIL UMULH SMULH UADDSAT SADDSAT USUBSAT
            SSUBSAT CLMUL CLMULR CLMULH""", "%a, %b", [a,b]),
        ("SHL LSHR ASHR USHLSAT SSHLSAT ROTL ROTR", "%a, %b(s32)", [a,b]),
        ("SCMP UCMP", "%a(s32), %b", [a,b]),
        ("FSHL FSHR", "%a, %b, %c(s32)", [a,b,c]),
        ("SBFX UBFX", "%a, %b(s32), %c", [a,b,c]),
        ("TRUNC", "%a(s48)", [(48,1234567891234)]),
        ("TRUNC_SSAT_S TRUNC_SSAT_U TRUNC_USAT_U", "%a(s64)", [(64,-12345678912)]),
        ("ZEXT SEXT", "%a(s16)", [(16,-2345)]),
        ("SITOFP UITOFP", "%a(s32)", [a]),
        ("FPTOSI FPTOUI", "%a(s32)", [(32,0x41440000)]),
        ("FPTOSI_SAT FPTOUI_SAT", "%a(s32)", [(32,0x7f800000)]),
        ("FPEXT", "%a(s16)", [(16,12445)]),
        ("FPTRUNC", "%a(s64)", [(64,4607458893166739456)]),
        ("MERGE_VALUES", "%a(s8), %b(s8), %c(s8), %e(s8)", [(8,x) for x in (21,43,65,87)])]:
        for op in names.split():
            yield single(op, args, uses)
    yield single("SEXT_INREG", [a], "%a", 12)
    yield single("INSERT", [a,(8,-78)], "%a, %b(s8)", 11)
    yield single("EXTRACT", [(64,-12345678912)], "%a(s64)", 11)


def observers(nodes):
    if nodes[0][1] == [32,1]:
        return """    $vgpr0 = COPY %c(s32)
    $vgpr1 = COPY %e(s32)
    SI_RETURN implicit $vgpr0, implicit $vgpr1
"""
    return """    $vgpr0 = COPY %d(s32)
    SI_RETURN implicit $vgpr0
"""


def constants(body, count):
    require(count in (1,2), "wrong number of observers")
    header, *defs, ret = body.splitlines()
    regs = [f"$vgpr{i}" for i in range(count)]
    require(header == "  bb.0:" and ret == "    SI_RETURN implicit " + ", implicit ".join(regs),
            "wrong return")
    values = {}
    for line in defs[:-count]:
        m = re.fullmatch(r"    (%\w+):_\(s32\) = G_CONSTANT i32 (-?\d+)", line)
        require(m and m[1] not in values and -(1<<31) <= int(m[2]) < (1<<31), "wrong materialized fold")
        values[m[1]] = int(m[2])
    sources = []
    for reg, line in zip(regs, defs[-count:], strict=True):
        m = re.fullmatch(r"    (\$vgpr\d+) = COPY (%\w+)\(s32\)", line)
        require(m and m[1] == reg and m[2] in values, "wrong copy")
        sources.append(m[2])
    require(set(sources) == values.keys(), "unused constant")
    return [values[k] for k in sources]


def check_original(nodes, row):
    # The fixtures allocate constants first, then one register per result.
    literals = nodes[0][2]
    # Equal literals share an e-class, even when MIR allocates two registers.
    refs = {}
    constants = []
    for arg in literals:
        _,w,value = arg
        k = refs.setdefault(tuple(arg),len(refs))
        constants.append(dict(id=k, type=f"s{w}", value=f"0x{int(value,16):X}"))
    require(canonical(row["constants"]) == canonical(constants), "wrong source constants")
    expected = []
    for i, (name, widths, operands) in enumerate(nodes):
        op, _, suffix = name.partition(":")
        args = [refs[tuple(arg)] for arg in operands]
        for j, w in enumerate(widths):
            k = len(refs)
            refs["n",i,j] = k
            node = dict(id=k, instr=len(literals)+i, reg=f"%{len(literals)+len(expected)}", uses=1,
                        op=op, type=f"s{w}", args=args)
            if op == "G_ICMP":
                node["pred"] = suffix
            if op in ("G_EXTRACT","G_INSERT","G_SEXT_INREG"):
                node["imm"] = int(suffix)
            if len(widths) > 1:
                node["res"] = j
            expected.append(node)
    facts = {"best","one","zero","not_poison","not_undef"}
    actual = [{k:v for k,v in item.items() if k not in facts} for item in row["original"]]
    require(canonical(actual) == canonical(expected), "wrong source instruction")


def obligation(nodes, values, row):
    literals = nodes[0][2]
    first = len(set(map(tuple,literals)))
    offsets = [0,2] if nodes[0][1] == [32,1] else [len(row["original"])-1]
    roots = [(first+i, len(literals)+i) for i in offsets]
    require(len(row["roots"]) == len(values) == len(roots), "missing fold root")
    observed = {}
    for (i, reg), value, binding in zip(roots, values, row["roots"], strict=True):
        selected = binding["optimized"]
        require(type(selected) is int and selected >= 0 and
                canonical(binding) == canonical(dict(reg=f"%{reg}", original=i, optimized=selected)),
                "wrong fold root")
        observed[i] = selected, value % (1<<32)
    ids = {}
    for item in row["optimized"]:
        k = item["id"]
        require(item.keys() == {"id","type","value"} and type(k) is int and k >= 0 and k not in ids
                and re.fullmatch(r"0x[0-9a-fA-F]{1,16}",item["value"]), "expected scalar constant")
        ids[k] = item
    outputs = []
    used = set()
    entries = [(i,j,w) for i,(_,ws,_) in enumerate(nodes) for j,w in enumerate(ws)]
    for (i,j,w), original in zip(entries,row["original"],strict=True):
        k = original["best"]
        require(type(k) is int and k in ids and original["op"] == nodes[i][0].partition(":")[0]
                and original["type"] == ids[k]["type"] == f"s{w}"
                and type(original.get("res",0)) is int and original.get("res",0) == j, "wrong result")
        used.add(k)
        n = int(ids[k]["value"],16)
        require(n < 1<<w, "constant out of range")
        if original["id"] in observed:
            require(observed.pop(original["id"]) == (k,n), "different extracted constant")
        pair = [["n",i,j],literal(w,n)]
        outputs.extend([pair,pair[::-1]])
    require(not observed and used == ids.keys(), "missing root or unused constant")
    return dict(inputs=[],nodes=nodes,guard=["true"],outputs=outputs)


def statements(before, after, regions):
    def bodies(text):
        return re.findall(r"^name: +(\w+)\n.*?^body: +\|\n(.*?)^\.\.\.", text, re.M | re.S)

    require(frame(before) == frame(after), "changed frame")
    for (name, source, nodes), (fn, pre), (out, post), row in zip(
            cases(), bodies(before), bodies(after), regions, strict=True):
        require(fn == out == row["fn"] == name, "wrong function")
        check_frame(before, name, TRIPLE)
        require(pre == "  bb.0:\n" + source + observers(nodes),
                "wrong source")
        require(canonical([row["version"],row["bb"],row["blocker"]]) == b'[3,0,""]'
                and row["triple"] == TRIPLE+"-amd-amdhsa" and row["stage"] == "pre-legalizer"
                and row["profitable"] is True and row["refinement"] is False and row["inputs"] == [],
                "wrong fold context")
        check_original(nodes, row)
        check_folds(nodes, row["rules"])
        yield obligation(nodes, constants(post, len(row["roots"])), row)


def fold_name(op, arity):
    if op == "G_MERGE_VALUES":
        return f"fold-merge-{arity}"
    if op == "G_UNMERGE_VALUES":
        return "fold-unmerge"
    if op.startswith("G_ICMP:"):
        return "fold-icmp-" + op.split(":")[1]
    return "fold-" + op.partition(":")[0][2:].lower().replace("_", "")


def fold_signatures():
    # The first instruction after the constants is the fold under test.
    signatures = {}
    for _, _, nodes in cases():
        op, _, args = nodes[0]
        name = fold_name(op, len(args))
        if not op.startswith("G_ICMP:"):
            op = op.partition(":")[0]
        pattern = " ".join("#" + var for var in "abcd"[:len(args)])
        suffix = " ; poison-exact" if op in ("G_FPTOSI","G_FPTOUI") else ""
        line = f"{name}: ({op} {pattern}) => $0{suffix}"
        require(signatures.setdefault(name,line) == line, "conflicting fold patterns")
    return signatures


def check_fold_dump(lines):
    expected = fold_signatures()
    actual = sorted(line for line in lines if line.startswith("fold-"))
    require(len(expected) == 90 and actual == sorted(expected.values()), "changed fold patterns")


def check_folds(nodes, rules):
    op, widths, args = nodes[0]
    # The pinned compiler swaps operands for these four comparisons.
    swapped = {"G_ICMP:ult":"G_ICMP:ugt", "G_ICMP:ule":"G_ICMP:uge",
               "G_ICMP:slt":"G_ICMP:sgt", "G_ICMP:sle":"G_ICMP:sge"}
    op = swapped.get(op, op)
    folds = {k:n for k,n in rules.items() if k.startswith("fold-")}
    require(canonical(folds) == canonical({fold_name(op,len(args)):len(widths)}),
            "wrong fold event or result count")


def fold_coverage(rows, names):
    # A swapped comparison can fire the opposite predicate's rule. Count
    # the compiler's events separately from source names and tuple proofs.
    hooks = {k for k in names if k.startswith("fold-")}
    observed = Counter()
    for row in rows:
        folds = {k:n for k,n in row["rules"].items() if k.startswith("fold-")}
        require(folds and folds.keys() <= hooks and all(type(n) is int and n > 0 for n in folds.values()),
                "missing or unexpected fold event")
        observed.update(folds)
    return dict(observed=dict(observed), unobserved=sorted(hooks - observed.keys()))


def collect():
    initial = proof_identity(FOLD_PROVER)
    binary = file_digest(BASELINE)
    mir = "".join(f"""---
name: {name}
tracksRegLiveness: true
body: |
  bb.0:
{source}{observers(nodes)}...
""" for name,source,nodes in cases())
    with TemporaryDirectory(dir=OUT) as tmp:
        path = Path(tmp)/"regions.jsonl"
        before, after = [subprocess.check_output([BASELINE, "-mtriple="+TRIPLE+"-amd-amdhsa",
            "-verify-machineinstrs", "-run-pass="+passes, "-gisel-egraph-mode=rewrite",
            "-gisel-egraph-export="+str(path), "-x", "mir", "-", "-o", "-"],
            text=True, input=mir, timeout=30) for passes in ("none","gisel-egraph-combiner")]
        rows = [json.loads(line,object_pairs_hook=unique) for line in path.read_bytes().splitlines()]
    jobs = list(statements(before,after,rows))
    require(len(jobs) == 104, "incomplete fold run")
    proofs = prove_chunk(jobs, prover=FOLD_PROVER)
    require(initial == proof_identity(FOLD_PROVER) and binary == file_digest(BASELINE), "changed fold checker")
    return dict(**initial, compiler=binary, before=digest(before), after=digest(after),
                regions=rows, proofs=proofs)


if __name__ == "__main__":
    path = OUT/"fold-regions.json"
    path.unlink(missing_ok=True)
    report = collect()
    path.write_bytes(canonical(report))
    print(len(report["proofs"]), "folded MIR regions")
