"""Classify the historical joint search separately from the selected catalogs."""
from collections import Counter
import gzip
import json
import subprocess

from catalog import CONSUMER, PIN, TOOL, joint
from coverage_report import domain
from joint_check import reconstruct
from worker import canonical, digest, require, unique


def classify(rules, paths, statements):
    for rule in rules:
        maps = domain(rule["plan"]["guards"]["width_maps"], rule["proofs"])
        proofs = {canonical(p["width_map"]):p for p in rule["proofs"]}
        for m in maps:
            proof = proofs[canonical(m)]
            require(proof["result"] == "unsat", "unexpected historical result")
            dag = joint(rule,dict(m))
            key = canonical(dag)
            yield dict(id=rule["id"],record=digest(rule),widths=m,
                       legacyFile=proof["smt2_file"],present=proof["smt2_file"] in paths,
                       statement=digest(dag) if dag else None,
                       coverage=statements.get(key,"unproved") if dag else "unsupported")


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
