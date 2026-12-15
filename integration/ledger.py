"""Index source references and the exact scope of each research observation."""
import argparse
from collections import defaultdict
import os
from pathlib import Path
import re
import subprocess

from catalog import CONSUMER, PIN
from coverage_report import OUT, inventory
from generic import TABLE, inventory as generic_inventory
from worker import HEADER, call, canonical, digest, identity, load, require


def source(root, rev, path):
    return subprocess.check_output(["git","-C",root,"show",rev+":"+path],text=True)


def references(text, prefix=""):
    refs = defaultdict(list)
    for i, line in enumerate(text.splitlines(),1):
        if line.startswith(prefix):
            for op in sorted(set(re.findall(r"\bG_\w+\b", line))):
                refs[op].append(i)
    return refs


def ledger():
    build = Path(os.environ["LLVM_BUILD_DIR"])
    cache = (build / "CMakeCache.txt").read_text()
    directory, = re.findall("^LLVM_SOURCE_DIR:STATIC=(.+)$",cache,re.M)
    llvm = Path(directory).parent
    rev = HEADER["llvm"]
    td = TABLE
    docs = "llvm/docs/GlobalISel/GenericOpcode.md"
    tracking = "llvm/lib/CodeGen/GlobalISel/GISelValueTracking.cpp"
    mi = "llvm/include/llvm/CodeGen/MachineInstr.h"
    impl = "lib/GIEGraph.cpp"
    definitions = source(llvm,rev,td)
    for op in ("G_SBFX","G_UBFX"):
        block = definitions.split("def " + op + " :",1)[1].split("}",1)[0]
        require("(ins type0:$src, type1:$lsb, type1:$width)" in block, "changed bit-field types")
    decls = {m.group(1):i for i,line in enumerate(definitions.splitlines(),1)
             if (m := re.match(r"def (G_\w+)\s*:",line))}
    refs = {docs:references(source(llvm,rev,docs),"### "),
            tracking:references(source(llvm,rev,tracking)),
            impl:references(source(CONSUMER,PIN,impl))}
    flags, = re.findall(r"getPoisonGeneratingFlags\(\)\s*\{\s*return ([^;]+);",
                        source(llvm,rev,mi))
    flags = [f.strip() for f in flags.split("|")]
    require(len(set(flags)) == 10, "unexpected poison mask")
    require(call("capabilities", [])["flags"] == [], "worker flag policy changed")
    folds = load(OUT/"folds.json")
    results = load(OUT/"results.json")
    require(folds["checker"] == identity() and results["checker"] == digest(folds["checker"])
            and results["artifacts"]["folds"] == digest(folds), "stale fold evidence")
    require(len(folds["counts"]) == 189, "incomplete operator inventory")
    regions = load(OUT/"mir/fold-regions.json")
    require(results["artifacts"]["mir/fold-regions"] == digest(regions), "stale region evidence")
    entries = {}
    for op in generic_inventory(llvm):
        entries[op] = dict(declaration={td:decls[op]},
                           mentions={k:v[op] for k,v in refs.items()}, folds=folds["counts"].get(op),
                           catalogStatements={}, deployment=False)
    require(folds["counts"].keys() <= entries.keys(), "unknown consumer opcode")
    for proof in regions["proofs"]:
        for op, _, _ in proof["dag"]["nodes"]:
            entries[op.partition(":")[0]].setdefault("foldedRegions", []).append(proof["index"])
    for row, dags in inventory():
        for d in dags:
            for op, widths, _ in d["nodes"]:
                name = op.partition(":")[0]
                statements = entries[name]["catalogStatements"]
                record = statements.setdefault(digest(d),dict(roles=[],results=[]))
                if row["role"] not in record["roles"]:
                    record["roles"].append(row["role"])
                if [op,widths] not in record["results"]:
                    record["results"].append([op,widths])
    return dict(llvm=rev,consumer=PIN,stage="pre-legalizer",target="gfx1100 pilot",
                scope=HEADER["profile"],evidence=digest(results),poisonFlagSource=mi,
                rejectedWorkerFlags=flags,
                exceptions={"G_XOR":"retained reads require matching choice sites across uses",
                            "G_ANYEXT":"byte choice fixtures and single-observer XOR extensions",
                            "G_FREEZE":"stable site model only",
                            "G_IMPLICIT_DEF":"no general per-use undef model",
                            "G_BRCOND":"no control-flow semantics"},
                operators=entries)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    args = parser.parse_args()
    path = OUT/"ledger.json"
    data = ledger()
    if args.check:
        require(path.read_bytes() == canonical(data), "changed operation ledger")
    else:
        path.write_bytes(canonical(data))
    print(len(data["operators"]), "operator declarations,",len(data["rejectedWorkerFlags"]), "poison flags")
