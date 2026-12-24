"""Prove the frozen research slice and replay independently imported requests."""
import argparse
from collections import Counter
from copy import deepcopy

from catalog import JOINT, XOR, TOOL, bits, carry, obligations, pinned
from worker import ROOT, call, canonical, checked_registry, digest, issue, load, replay, require

OUT = ROOT / ".build"


def binding(w, x, z=0, o=0):
    return [bits(w,n) for n in (x,z,o)]


def examples(rows):
    xor = next(d for name,m,k,d in rows if name == XOR and m == [[8,8]] and k == "dnf")
    joint, = [d for name,_,_,d in rows if name == JOINT]
    weak = dict(deepcopy(xor), guard=["required",8,1,"fe"])
    wrong = deepcopy(joint)
    wrong["nodes"][2][0] = "G_OR"
    swapped = deepcopy(joint)
    nodes = swapped["nodes"]
    nodes[1],nodes[2] = nodes[2],nodes[1]
    swapped["outputs"] = [[["n",0,0],["n",1,0]], [["n",2,0],["n",0,0]]]
    # The missing zero bit violates XOR elimination. For both joint mutants
    # x must have a set bit inside the AND mask and another outside it.
    missing = int(weak["guard"][3],16) ^ 0xff
    mask, = [int(a[2],16) for a in nodes[0][2] if a[0] == "lit"]
    require(0 < mask < (1 << 64) - 1, "partial joint mask")
    outside = (1 << 64) - 1 - mask
    model = (mask & -mask) | (outside & -outside)
    return [dict(dag=weak,witness=[binding(8,0),binding(8,missing,255 ^ missing,missing)]),
            *[dict(dag=d,witness=[binding(64,model)]) for d in (wrong,swapped)]]


def run(path, fresh):
    rows = list(obligations())
    require(Counter(k for _,_,k,_ in rows) == {"commuted":4,"dnf":149,"joint":42}, "coverage")
    bindings = {r["id"]: dict(plan=r["plan"], source=r["source"],
                                  guards=r["candidate"]["required_guards"])
                for r in pinned(TOOL / "joint/rules.json")["rules"]}
    registry = checked_registry()
    jobs, report = [], []
    for name,m,k,d in rows:
        ok = canonical(d) in registry
        report.append(dict(id=name,widths=m,role=k,statement=digest(d) if d else None,
                           status="pending" if ok else "unsupported"))
        if k == "joint":
            report[-1]["bindings"] = bindings[name]
        if ok:
            jobs.append(dict(dag=d))
        require(ok, f"missing proof for {name} {m}")
    jobs.append(dict(dag=carry()))
    jobs.extend(examples(rows))
    if fresh:
        manifests = [issue(jobs[i:i+64]) for i in range(0,len(jobs),64)]
    else:
        manifests = load(path)
    certs = []
    for i, manifest in zip(range(0,len(jobs),64), manifests, strict=True):
        certs.extend(replay(jobs[i:i+64], manifest))
    require([c["status"] for c in certs] == ["proved"]*(len(jobs)-3)+["refuted"]*3, "verdicts")
    for c in certs[:-3]:
        require(registry[canonical(c["dag"])] == c["lemma"], "wrong kernel theorem")
    for r,c in zip((r for r in report if r["status"] == "pending"), certs[:-4], strict=True):
        r.update(status="replayed", lemma=c["lemma"])
    check_examples(jobs[-3:], certs[-3:])
    # Dropping a mask is legal only when the remaining constraints imply it.
    queries = [dict(width=8,lhs=["ff","00"],rhs=["fe","00"]),
               dict(width=8,lhs=["fe","00"],rhs=["ff","00"])]
    results = call("implies", queries)
    require(results == [dict(status="proved"),dict(status="refuted",value="01")],
            "mask implication")
    require(call("feasible", [dict(width=8,lhs=certs[-3]["witness"][1][1:])]) ==
            [dict(status="feasible",value=results[1]["value"])], "infeasible mask")
    if fresh:
        path.write_bytes(canonical(manifests))
        (OUT/"coverage.json").write_bytes(canonical(report))
    else:
        require((OUT/"coverage.json").read_bytes() == canonical(report), "changed pilot coverage")
    for role in ("dnf","commuted","joint"):
        subset = [r for r in report if r["role"] == role]
        proved = [r for r in subset if r["status"] == "replayed"]
        print(role, len(set(r["id"] for r in proved)), "IDs", len(proved), "/", len(subset))
    print("UADDO and three refutations replayed")
    return certs


def check_examples(jobs, certs):
    weak, wrong, swapped = jobs
    missing = int(weak["witness"][1][0], 16)
    x = int(wrong["witness"][0][0], 16)
    mask, = [int(a[2],16) for a in wrong["dag"]["nodes"][0][2] if a[0] == "lit"]
    a, b = x & mask, x & ~mask
    expected_outputs = [[[missing,0]], [[a,a],[b,x]], [[a,b],[b,a]]]
    for job,c,expected in zip((weak,wrong,swapped),certs,expected_outputs,strict=True):
        require(job["witness"] == c["witness"], "wrong replay witness")
        obs = c["observed"]
        require(obs["guard"] and [[int(v,16) for v in p] for p in obs["outputs"]] == expected,
                "wrong counterexample")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    OUT.mkdir(exist_ok=True)
    run(OUT/"certificates.json", not parser.parse_args().check)
