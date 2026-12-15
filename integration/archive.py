"""Classify the historical joint search separately from the selected catalogs."""
from collections import Counter
import gzip
import json
import subprocess

from catalog import CONSUMER, PIN, TOOL, Graph, joint, literal
from coverage_report import domain
from joint_check import reconstruct
from worker import canonical, digest, require, unique


def shared_statement(rule, widths):
    """Cut the retained i1 prefix at its single unchanged live-out."""
    reconstruct(rule)
    src, dst = rule["source"], rule["candidate"]
    nodes, target = src["instrs"], dst["new_instruction_dag"]
    kept = dst["reused_source_instructions"]
    if (widths != {1:1} or not kept or kept != list(range(len(kept))) or
            not any(n["op"] == "G_FREEZE" for n in nodes[:len(kept)]) or
            any(x["w"] != 1 for x in src["inputs"]) or
            any(n["ws"] != [1] or n.get("flags") or n.get("attr") is not None
                for n in nodes + target) or
            any(n["op"] not in ("G_FREEZE", "G_OR") for n in nodes[:len(kept)])):
        return None
    root = [kept[-1], 0]
    if dst["output_mapping"][0] != dict(output=root, value=["n",*root]):
        return None
    # Quantify over the retained value, including poison. No remaining
    # instruction may access another definition inside the cut.
    values = {("n", *root): ["in",0,1], ("lit","1",1): literal(1,1)}
    inputs = [1]
    for kind, start, suffix in (("n",len(kept),nodes[len(kept):]), ("t",0,target)):
        for i, node in enumerate(suffix, start):
            if node["op"] not in ("G_OR", "G_XOR", "G_ADD"):
                return None
            for arg in node["args"]:
                if arg[0] == "in" and tuple(arg) not in values:
                    x = src["inputs"][arg[1]]
                    if "const" in x:
                        values[tuple(arg)] = literal(1, int(x["const"],16))
                    else:
                        values[tuple(arg)] = ["in",len(inputs),1]
                        inputs.append(1)
                if tuple(arg) not in values:
                    return None
            values[kind,i,0] = node["op"], 1, [values[tuple(a)] for a in node["args"]]
    pairs = []
    for p in dst["output_mapping"]:
        a, b = ("n", *p["output"]), tuple(p["value"])
        if a not in values or b not in values:
            return None
        pairs.append((values[a], values[b]))
    return Graph().dag(inputs, ["true"], pairs)


def classify(rules, paths, statements, *, shared=False):
    for rule in rules:
        maps = domain(rule["plan"]["guards"]["width_maps"], rule["proofs"])
        proofs = {canonical(p["width_map"]):p for p in rule["proofs"]}
        for m in maps:
            proof = proofs[canonical(m)]
            require(proof["result"] == "unsat", "unexpected historical result")
            dag = joint(rule,dict(m))
            retained = shared and dag is None
            if retained:
                dag = shared_statement(rule, dict(m))
            key = canonical(dag)
            row = dict(id=rule["id"],record=digest(rule),widths=m,
                       legacyFile=proof["smt2_file"],present=proof["smt2_file"] in paths,
                       statement=digest(dag) if dag else None,
                       coverage=statements.get(key,"unproved") if dag else "unsupported")
            if retained and dag:
                row["retainedOutput"] = 0
            yield row


def snapshot():
    root = TOOL/"joint"
    path = root/"measured/candidates.json.gz"
    raw = subprocess.check_output(["git","-C",CONSUMER,"show",PIN+":"+str(path.relative_to(CONSUMER))])
    require(raw == path.read_bytes(), "changed historical archive")
    rules = json.loads(gzip.decompress(raw), object_pairs_hook=unique)["rules"]
    paths = subprocess.check_output(["git","-C",root,"ls-tree","-r","--name-only",
                                     PIN,"--","proofs"],text=True).splitlines()
    require(len({r["id"] for r in rules}) == len(rules) == 1187, "historical records")
    for rule in rules:
        reconstruct(rule)
    return rules, set(paths)


def archive(registry, candidates):
    # Match complete scalar propositions only. An identical DAG says nothing
    # about the historical match plan or the validity of a saved SMT file.
    statements = dict.fromkeys(registry,"registry")
    for c in candidates:
        if c["tier"] == "kernel":
            statements[canonical(c["dag"])] = "kernel"
    rules, paths = snapshot()
    rows = list(classify(rules,paths,statements))
    require(len(rows) == 2366 and sum(r["present"] for r in rows) == 30, "historical maps")
    return dict(scope="statement overlap only",records=len(rules),maps=len(rows),
                missingLegacyFiles=sum(not r["present"] for r in rows),
                coverage=Counter(r["coverage"] for r in rows),obligations=rows)
