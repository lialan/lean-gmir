"""Check positive mask implications on arbitrary consistent scalar facts."""
import argparse
from collections import Counter
from functools import cache
import json
import subprocess
import sys

from catalog import PIN, TOOL, pinned
from worker import ROOT, canonical, digest, require, toolchain, unique

sys.path.insert(0, str(TOOL))
from girs import fp, precond, valuefacts


@cache
def ranges(w):
    return [valuefacts.int_range(w,s,b) for s in (False,True) for b in (8,16,32,64)]


def clause(vw, rw, pred):
    def width(i):
        require(type(i) is int and 0 <= i < len(vw), "fact variable")
        return vw[i]

    def mask(b,i):
        require(b in ("Z","O"), "fact term")
        return dict(i=i,w=width(i),one=b=="O")

    fixed, other = [], []
    for atom in pred:
        match atom:
            case ("nofpe", i):
                require(width(i) == fp.ENV_BITS == 4 and fp.ENV_IGNORE == 8, "FP environment")
                fixed.append(dict(span=dict(t=mask("O",i),start=3,stop=4)))
            case ("finv", i):
                w = width(i)
                require(fp.is_format(w), "FP inverse")
                other.append(dict(inverse=dict(t=mask("O",i),fraction=fp.FORMATS[w][1]-1)))
            case (str() as op, i) if op.startswith("is_") and op[3:] in fp.LITERALS:
                w = width(i)
                require(fp.is_format(w), "FP literal")
                fixed.append(dict(literal=dict(t=mask("O",i),bits=fp.literal_bits(op[3:],w))))
            case ("fpclass", i, allowed):
                require(fp.is_format(width(i)) and type(allowed) is int and
                        0 <= allowed <= valuefacts.ALL, "FP class")
                fixed.append(dict(classes=dict(t=mask("O",i),allowed=allowed)))
            case ("fprange", i, signed, bits):
                w = width(i)
                require(fp.is_format(w) and type(signed) is bool and type(bits) is int
                        and bits in (8,16,32,64), "FP range")
                lo,hi = valuefacts.int_range(w,signed,bits)
                fixed.append(dict(bounds=dict(t=mask("O",i),lo=lo,hi=hi,ranges=ranges(w))))
            case ("fpintegral", i):
                require(fp.is_format(width(i)), "FP integral")
                fixed.append(dict(integral=dict(t=mask("O",i))))
            case ("fitsfp", i, signed, fw):
                require(type(signed) is bool and type(fw) is int and fp.is_format(fw), "FP format")
                e,p = fp.FORMATS[fw]
                other.append(dict(fits=dict(t=mask("Z",i),signed=signed,precision=p,emax=(1<<(e-1))-1)))
            case ("def", i):
                fixed.append(dict(defined=dict(t=mask("O",i))))
            case ("one", i):
                fixed.append(dict(span=dict(t=mask("O",i),start=0,stop=1)))
                fixed.append(dict(span=dict(t=mask("Z",i),start=1,stop=width(i))))
            case ("all" | "msb" as op, (kind,i)):
                w = width(i)
                fixed.append(dict(span=dict(t=mask(kind,i),start=0 if op=="all" else w-1,stop=w)))
            case ("lowones" | "hiones" as op, (kind,i), j):
                w = width(i)
                n = rw if j == "r" else width(j)
                require(n <= w, "fact mask")
                start,stop = (0,n) if op=="lowones" else (n,w)
                fixed.append(dict(span=dict(t=mask(kind,i),start=start,stop=stop)))
            case ("all2", (a,i), (b,j)):
                require(width(i) == width(j), "all2 widths")
                other.append(dict(union=dict(t=mask(a,i),u=mask(b,j))))
            case ("ltw",i,j):
                other.append(dict(threshold=dict(t=mask("Z",i),n=width(j))))
            case ("ugew",i,j):
                other.append(dict(threshold=dict(t=mask("O",i),n=rw if j=="r" else width(j))))
            case ("ule" | "ult" as op,i,j):
                other.append(dict(compare=dict(t=mask("Z",i),u=mask("O",j),strict=op=="ult")))
            case ("abits",i,j):
                other.append(dict(active=dict(t=mask("Z",i),u=mask("O",j))))
            case ("lead" | "trail" | "leadc" | "trailc" as op,(kind,i),j):
                c = op.endswith("c")
                other.append(dict(count=dict(t=mask(kind,i),u=mask("O" if c else "Z",j),
                                             lead=op.startswith("lead"),complement=c)))
            case _:
                raise ValueError("unsupported fact atom")
    return fixed + other


def check(jobs):
    requests = []
    for vw,rw,p,d in jobs:
        require(0 < len(vw) <= 16 and all(type(w) is int and 0 < w <= 256 for w in [*vw,rw]),
                "fact widths")
        requests.append((clause(vw,rw,p), [clause(vw,rw,q) for q in d]))
    toolchain()
    raw = canonical(requests)
    require(len(raw) <= 4194304, "fact batch")
    cmd = ["lean","--run","integration/FactImplication.lean"]

    def replay():
        return json.loads(subprocess.check_output(cmd, cwd=ROOT, input=raw+b"\n", timeout=60),
                          object_pairs_hook=unique)

    statuses = replay()
    require(canonical(statuses) == canonical(replay()), "changed implication replay")
    results = []
    for (vw,rw,p,d),(s,model) in zip(jobs,statuses,strict=True):
        require(s in ("proved","refuted","vacuous") and type(model) is list and
                (s == "refuted" or not model), "fact result")
        result = dict(status=s)
        if s == "refuted":
            facts = [[0,0,False] for _ in vw]
            for (i,k), value in model:
                require(type(i) is int and 0 <= i < len(vw) and type(k) is int and
                        0 <= k <= vw[i]+27 and type(value) is bool, "fact model")
                if k > vw[i]:
                    require(value and fp.is_format(vw[i]), "FP model")
                    if len(facts[i]) == 3:
                        facts[i] = list(valuefacts.pack(facts[i]))
                    if k >= vw[i]+12:
                        j,end = divmod(k-vw[i]-12,2)
                        bound = ranges(vw[i])[j][end]
                        old = facts[i][5+end]
                        facts[i][5+end] = bound if old is None else min(old,bound)
                    elif k == vw[i]+11:
                        facts[i][4] = True
                    else:
                        facts[i][3] &= ~(1 << (k-vw[i]-1))
                    continue
                if k == vw[i]:
                    require(value, "negative definedness")
                    facts[i][2] = True
                else:
                    facts[i][int(value)] |= 1 << k
            require(all(len(f) == 3 or (f[5] is None) == (f[6] is None) for f in facts),
                    "missing FP endpoint")
            facts = list(map(tuple,facts))
            require(all(not z & o for z,o,*_ in facts) and precond.eval_pred(p,facts,vw,rw)
                    and not precond.eval_dnf(d,facts,vw,rw), "invalid fact counterexample")
            result["facts"] = facts
        results.append(result)
    return results


def queries():
    keys = []
    jobs = []
    removals = []
    removed = []
    for rule in pinned(TOOL/"rules.json")["rules"]:
        for index,alt in enumerate(rule["disjuncts"] + rule["unselected_disjuncts"]):
            p = [precond.atom_from_json(a) for a in alt["pred_json"]]
            for mapping in alt["width_maps"]:
                widths = dict(mapping)
                vw = [widths[w] for w in rule["vw"]]
                rw = widths[rule["source_json"]["w"]]
                key = dict(rule=rule["id"], clause=index, selected=index < len(rule["disjuncts"]),
                           mapping=mapping)
                keys.append(key)
                jobs.append((vw,rw,p,[p]))
                # Is the original guard still guaranteed after dropping one atom?
                for i in range(len(p)):
                    removed.append(dict(key, dropped=i))
                    removals.append((vw,rw,p[:i]+p[i+1:],[p]))
    require(len(jobs) == 595 and len(removals) == 567, "fact coverage")
    return jobs, removals, keys + removed


def catalog():
    jobs, removals, keys = queries()
    requests = jobs + removals
    results = check(requests)
    status = Counter(r["status"] for r in results[:len(jobs)])
    changed = Counter(r["status"] for r in results[len(jobs):])
    require(status == {"proved":571,"vacuous":24}, "guard feasibility")
    require(changed == {"refuted":543,"proved":24}, "guard implication")
    sources = [ROOT/"integration"/name for name in ("FactImplication.lean","fact_implication.py")]
    sources += [TOOL/"girs"/name for name in ("precond.py","fp.py","valuefacts.py")]
    return dict(pin=PIN, lean=toolchain(), sources={str(p.relative_to(ROOT)): digest(p.read_text())
                for p in sources}, feasibility=status, removals=changed,
                queries=[dict(**key, request=q, result=r)
                         for key,q,r in zip(keys,requests,results,strict=True)])


def validate(saved):
    require(canonical(saved) == canonical(catalog()), "changed guard evidence")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    path = ROOT/".build/guards.json"
    if parser.parse_args().check:
        require(path.read_bytes() == canonical(catalog()), "changed guard evidence")
    else:
        path.unlink(missing_ok=True)
        data = catalog()
        path.write_bytes(canonical(data))
        print("595 clause maps",data["feasibility"],"567 atom removals",data["removals"])
