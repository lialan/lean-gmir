"""Check positive mask implications on arbitrary consistent scalar facts."""
from collections import Counter
import json
import subprocess
import sys

from catalog import TOOL, pinned
from worker import ROOT, canonical, require, toolchain

sys.path.insert(0, str(TOOL))
from girs import precond


SUPPORTED = {"def", "one", "all", "msb", "lowones", "hiones"}


def clause(vw, rw, pred):
    def width(i):
        require(type(i) is int and 0 <= i < len(vw), "fact variable")
        return vw[i]

    bits = []
    for atom in pred:
        match atom:
            case ("def", i):
                bits.append(((i, width(i)), True))
            case ("one", i):
                bits.extend(((i,k), k == 0) for k in range(width(i)))
            case ("all" | "msb" as op, (kind,i)):
                w = width(i)
                require(kind in ("Z","O"), "fact term")
                bits.extend(((i,k), kind == "O") for k in range(0 if op == "all" else w-1,w))
            case ("lowones" | "hiones" as op, (kind,i), j):
                w = width(i)
                n = rw if j == "r" else width(j)
                require(kind in ("Z","O") and n <= w, "fact mask")
                indices = range(n) if op == "lowones" else range(n,w)
                bits.extend(((i,k), kind == "O") for k in indices)
            case _:
                raise ValueError("unsupported fact atom")
    return list(dict.fromkeys(bits))


def check(jobs):
    requests = []
    for vw,rw,p,d in jobs:
        require(0 < len(vw) <= 16 and all(type(w) is int and 0 < w <= 256 for w in [*vw,rw]),
                "fact widths")
        requests.append((clause(vw,rw,p), [clause(vw,rw,q) for q in d]))
    toolchain()
    raw = canonical(requests)
    require(len(raw) <= 4194304, "fact batch")
    cmd = ["lake","env","lean","--run","integration/FactImplication.lean"]

    def replay():
        return json.loads(subprocess.check_output(cmd, cwd=ROOT, input=raw+b"\n", timeout=60))

    statuses = replay()
    require(statuses == replay(), "changed implication replay")
    results = []
    for (vw,rw,p,d),(lhs,_),s in zip(jobs,requests,statuses,strict=True):
        require(s in ("proved","refuted","vacuous"), "fact result")
        result = dict(status=s)
        if s == "refuted":
            facts = [[0,0,False] for _ in vw]
            for (i,k), value in lhs:
                if k == vw[i]:
                    facts[i][2] = True
                else:
                    facts[i][int(value)] |= 1 << k
            facts = list(map(tuple,facts))
            require(all(not z & o for z,o,_ in facts) and precond.eval_pred(p,facts,vw,rw)
                    and not precond.eval_dnf(d,facts,vw,rw), "invalid fact counterexample")
            result["facts"] = facts
        results.append(result)
    return results


def catalog():
    jobs = []
    removals = []
    for rule in pinned(TOOL/"rules.json")["rules"]:
        for alt in rule["disjuncts"] + rule["unselected_disjuncts"]:
            p = [precond.atom_from_json(a) for a in alt["pred_json"]]
            if any(a[0] not in SUPPORTED for a in p):
                continue
            for mapping in alt["width_maps"]:
                widths = dict(mapping)
                vw = [widths[w] for w in rule["vw"]]
                rw = widths[rule["source_json"]["w"]]
                jobs.append((vw,rw,p,[p]))
                # Is the original guard still guaranteed after dropping one atom?
                for i in range(len(p)):
                    removals.append((vw,rw,p[:i]+p[i+1:],[p]))
    count = len(jobs)
    results = check(jobs + removals)
    require(count == 307 and len(removals) == 148, "fact coverage")
    require(all(r["status"] == "proved" for r in results[:count]), "inconsistent premise")
    verdicts = Counter(r["status"] for r in results[count:])
    require(verdicts == {"refuted":148}, "changed fact implications")
    print(count, "of 595 clause maps,",len(removals),"atom removals",verdicts)


if __name__ == "__main__":
    catalog()
