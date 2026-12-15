"""Offline constant results from whole AMDGPU regions absent from the op dump."""
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from applications import BASELINE, OUT, digest as file_digest
from candidates import proof_identity, prove
from catalog import literal
from instances import check_frame
from materialize import TRIPLE, frame
from worker import canonical, digest, require, unique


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


def constant(body):
    m = re.fullmatch(r"""  bb\.0:
    (%\w+):_\(s32\) = G_CONSTANT i32 (-?\d+)
    \$vgpr0 = COPY \1\(s32\)
    SI_RETURN implicit \$vgpr0
""", body)
    require(m and -(1<<31) <= int(m[2]) < (1<<31), "wrong materialized fold")
    return int(m[2])


def check_original(nodes, row):
    # The fixtures allocate constants first, then one register per result.
    literals = nodes[0][2]
    constants = [dict(id=i, type=f"s{w}", value=f"0x{int(value,16):X}")
                 for i, (_,w,value) in enumerate(literals)]
    require(canonical(row["constants"]) == canonical(constants), "wrong source constants")
    refs = {tuple(arg): i for i, arg in enumerate(literals)}
    expected = []
    for i, (name, widths, operands) in enumerate(nodes):
        op, _, suffix = name.partition(":")
        args = [refs[tuple(arg)] for arg in operands]
        for j, w in enumerate(widths):
            k = len(refs)
            refs["n",i,j] = k
            node = dict(id=k, instr=len(literals)+i, reg=f"%{k}", uses=1,
                        op=op, type=f"s{w}", args=args)
            if op == "G_ICMP":
                node["pred"] = suffix
            if op == "G_EXTRACT":
                node["imm"] = int(suffix)
            if len(widths) > 1:
                node["res"] = j
            expected.append(node)
    facts = {"best","one","zero","not_poison","not_undef"}
    actual = [{k:v for k,v in item.items() if k not in facts} for item in row["original"]]
    require(canonical(actual) == canonical(expected), "wrong source instruction")


def obligation(nodes, value, row):
    binding, = row["roots"]
    selected = binding["optimized"]
    require(type(selected) is int and selected >= 0 and
            canonical(binding) == canonical(dict(reg="%3", original=3, optimized=selected)),
            "wrong fold root")
    # Each fixture has two instructions after the constants. Check the
    # extracted intermediate results as well, including both unmerge slots.
    ids = {}
    for item in row["optimized"]:
        k = item["id"]
        require(item.keys() == {"id","type","value"} and type(k) is int and k >= 0 and k not in ids
                and re.fullmatch(r"0x[0-9a-fA-F]{1,16}",item["value"]), "expected scalar constant")
        ids[k] = item
    outputs = []
    entries = [(i,j,w) for i,(_,ws,_) in enumerate(nodes) for j,w in enumerate(ws)]
    for (i,j,w), original in zip(entries,row["original"],strict=True):
        k = original["best"]
        require(type(k) is int and k in ids and original["op"] == nodes[i][0].partition(":")[0]
                and original["type"] == ids[k]["type"] == f"s{w}"
                and type(original.get("res",0)) is int and original.get("res",0) == j, "wrong result")
        n = int(ids.pop(k)["value"],16)
        require(n < 1<<w, "constant out of range")
        if i == 1:
            require(k == selected and original["reg"] == "%3" and original["id"] == 3
                    and value % (1<<32) == n, "different extracted constant")
        pair = [["n",i,j],literal(w,n)]
        outputs.extend([pair,pair[::-1]])
    require(not ids, "unused constant")
    return dict(inputs=[],nodes=nodes,guard=["true"],outputs=outputs)


def statements(before, after, regions):
    def bodies(text):
        return re.findall(r"^name: +(\w+)\n.*?^body: +\|\n(.*?)^\.\.\.", text, re.M | re.S)

    require(frame(before) == frame(after), "changed frame")
    for (name, source, nodes), (fn, pre), (out, post), row in zip(
            cases(), bodies(before), bodies(after), regions, strict=True):
        require(fn == out == row["fn"] == name, "wrong function")
        check_frame(before, name, TRIPLE)
        require(pre == "  bb.0:\n" + source + "    $vgpr0 = COPY %d(s32)\n    SI_RETURN implicit $vgpr0\n",
                "wrong source")
        require(row["triple"] == TRIPLE+"-amd-amdhsa" and row["stage"] == "pre-legalizer"
                and row["profitable"] is True and row["refinement"] is False and row["inputs"] == [],
                "wrong fold context")
        check_original(nodes, row)
        yield obligation(nodes, constant(post), row)


def collect():
    initial = proof_identity()
    binary = file_digest(BASELINE)
    mir = "".join(f"""---
name: {name}
tracksRegLiveness: true
body: |
  bb.0:
{source}    $vgpr0 = COPY %d(s32)
    SI_RETURN implicit $vgpr0
...
""" for name,source,_ in cases())
    with TemporaryDirectory(dir=OUT) as tmp:
        path = Path(tmp)/"regions.jsonl"
        before, after = [subprocess.check_output([BASELINE, "-mtriple="+TRIPLE+"-amd-amdhsa",
            "-verify-machineinstrs", "-run-pass="+passes, "-gisel-egraph-mode=rewrite",
            "-gisel-egraph-export="+str(path), "-x", "mir", "-", "-o", "-"],
            text=True, input=mir, timeout=30) for passes in ("none","gisel-egraph-combiner")]
        rows = [json.loads(line,object_pairs_hook=unique) for line in path.read_bytes().splitlines()]
    jobs = list(statements(before,after,rows))
    require(len(jobs) == 15, "incomplete fold run")
    proofs = prove(jobs)
    require(initial == proof_identity() and binary == file_digest(BASELINE), "changed fold checker")
    return dict(**initial, compiler=binary, before=digest(before), after=digest(after),
                regions=rows, proofs=proofs)


if __name__ == "__main__":
    path = OUT/"fold-regions.json"
    path.unlink(missing_ok=True)
    report = collect()
    path.write_bytes(canonical(report))
    print(len(report["proofs"]), "folded MIR regions")
