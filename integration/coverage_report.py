"""Account for every stored obligation independently of target selection."""
import argparse
import ast
from collections import Counter
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from catalog import CONSUMER, PIN, TOOL, joint, ordinary, pinned
from replay import sample
from worker import ROOT, call, canonical, checked_registry, digest, issue, load, replay, require

OUT = ROOT / ".build"


def imports():
    paths = subprocess.check_output(["git", "-C", CONSUMER, "ls-tree", "-r",
                                     "--name-only", PIN], text=True).splitlines()
    scripts = [p for p in paths if p.endswith(".py")]
    changes = subprocess.check_output(["git", "-C", CONSUMER, "diff", "--name-only", PIN],
                                      text=True).splitlines()
    changes.extend(subprocess.check_output(["git", "-C", CONSUMER, "ls-files", "--others",
                                            "--exclude-standard"], text=True).splitlines())
    result = {}
    for version in ("original", "patched"):
        clients = []
        for path in sorted(set(scripts + [p for p in changes if p.endswith(".py")])):
            if version == "original" and path not in scripts:
                continue
            data = (subprocess.check_output(["git", "-C", CONSUMER, "show", PIN + ":" + path])
                    if version == "original" and path in changes else (CONSUMER / path).read_bytes())
            for n in ast.walk(ast.parse(data)):
                if ((isinstance(n, ast.Import) and any(a.name == "z3" for a in n.names)) or
                        (isinstance(n, ast.ImportFrom) and n.module == "z3")):
                    clients.append(path)
                    break
        result[version] = clients
    require(len(scripts) == 100 and len(result["original"]) == 33, "unexpected consumer pin")
    return result


def domain(maps, saved):
    for m in maps:
        require(m and len(dict(m)) == len(m) and all(type(w) is int and w > 0
                for pair in m for w in pair), "invalid width map")
    require(maps and len({tuple(map(tuple, sorted(m))) for m in maps}) == len(maps),
            "duplicate or empty domain")
    require(Counter(map(canonical, maps)) == Counter(canonical(p["width_map"]) for p in saved),
            "saved domain mismatch")
    return maps


def ordinary_rows(r):
    groups = {}
    for role in ("disjuncts", "unselected_disjuncts"):
        for i, d in enumerate(r[role]):
            for m in domain(d["width_maps"], d["proofs"]):
                if role == "disjuncts":
                    groups.setdefault(tuple(map(tuple, m)), []).append(i)
                yield role, m, [i]
    maps = [[list(pair) for pair in key] for key in groups]
    for m, indices in zip(domain(maps, r["semantic_status"]["dnf_proofs"]),
                          groups.values(), strict=True):
        yield "dnf", m, indices


def inventory():
    rules = pinned(TOOL / "rules.json")["rules"]
    require(len({r["id"] for r in rules}) == len(rules) == 128, "ordinary inventory")
    for r in rules:
        for role, m, indices in ordinary_rows(r):
            clauses = r["disjuncts" if role == "dnf" else role]
            dags = [ordinary(r, dict(m), clause=clauses[i]) for i in indices]
            yield dict(id=r["id"], role=role, widths=m, clauses=indices, record=digest(r)), dags

    selected = set()
    for role, filename in [("joint", "rules"), ("candidate", "candidates")]:
        for r in pinned(TOOL / f"joint/{filename}.json")["rules"]:
            key = canonical([r[k] for k in ("id", "schema", "kind", "source", "candidate", "plan")])
            if role == "joint":
                selected.add(key)
            for m in domain(r["plan"]["guards"]["width_maps"], r["proofs"]):
                yield dict(id=r["id"], role=role, widths=m, record=digest(r),
                           selectedRecord=key in selected), [joint(r, dict(m))]


def impossible_guard(d):
    # An all-ones observation forces umax to be at least 2^v - 1.
    if d and d["guard"][0] == "boundedOnes":
        _, w, v = d["guard"]
        return (1 << v) - 1 >= w
    return False


def trials(d):
    # Probe zero, then vary a single input at width and mask boundaries.
    ws = d["inputs"]
    sizes = set(ws).union(*(n[1] for n in d["nodes"]))
    zero = [0] * len(ws)
    yield zero
    for i,w in enumerate(ws):
        for value in sorted({1, *sizes, *((1 << k) - 1 for k in sizes)}):
            if value < 1 << w:
                xs = zero.copy()
                xs[i] = value
                yield xs


def witnesses(pairs):
    unique = {canonical(d): d for _,ds in pairs for d in ds if d and not impossible_guard(d)}
    jobs = [dict(dag=d, samples=[[sample(w,v,~v,v) for w,v in zip(d["inputs"],xs,strict=True)]
                                 for xs in trials(d)]) for d in unique.values()]
    found = {}
    for i in range(0,len(jobs),32):
        group = jobs[i:i+32]
        for job, result in zip(group,call("evalBatch",group),strict=True):
            d = job["dag"]
            for inputs,row in zip(job["samples"],result["rows"],strict=True):
                if row["guard"] and all("poison" not in pair for pair in row["outputs"]):
                    require(row["refines"], "defined counterexample")
                    found[canonical(d)] = inputs
                    break
            else:
                raise ValueError(f"missing defined witness for {d}")
    for item,ds in pairs:
        item["witnesses"] = [found.get(canonical(d)) for d in ds]


def qualify(rows, registry, saved=None):
    # Reuse only identical scalar propositions. A DNF is covered when every
    # applicable branch has a proof, including maps with overlapping clauses.
    jobs = {canonical(d):dict(dag=d, samples=[]) for _, dags in rows for d in dags
            if d and canonical(d) in registry}
    items = list(jobs.values())
    manifests = []
    starts = range(0, len(items), 64)
    if saved is not None:
        require(type(saved) is list and len(saved) == len(starts), "manifest coverage")
    for i in starts:
        batch = items[i:i+64]
        manifest = issue(batch) if saved is None else saved[len(manifests)]
        for c in replay(batch, manifest):
            require(c["status"] == "proved" and registry[canonical(c["dag"])] == c["lemma"],
                    "wrong registry theorem")
        manifests.append(manifest)
    for item, dags in rows:
        item["status"] = "unverified"
        if dags and all(map(impossible_guard, dags)):
            item["infeasibleGuard"] = True
        if dags and all(canonical(d) in jobs for d in dags):
            item.update(status="replayed", statements=[digest(d) for d in dags],
                        lemmas=[registry[canonical(d)] for d in dags])
    return manifests


def report(check=False):
    pairs = list(inventory())
    rows = [r for r,_ in pairs]
    total = Counter(r["role"] for r in rows)
    require(total == dict(disjuncts=557, unselected_disjuncts=38, dnf=555,
                          joint=42, candidate=318), "wrong obligation counts")
    path = OUT / "inventory.json"
    saved = load(path)["manifests"] if check else None
    require(not check or type(saved) is list, "invalid inventory certificates")
    manifests = qualify(pairs, checked_registry(), saved)
    witnesses(pairs)
    covered = Counter(r["role"] for r in rows if r["status"] == "replayed")
    empty = Counter(r["role"] for r in rows if r.get("infeasibleGuard"))
    require(empty == {"disjuncts":24, "dnf":24}, "unexpected infeasible domain")
    matching = sum(r["role"] == "candidate" and r["selectedRecord"] for r in rows)
    for role in ("disjuncts", "unselected_disjuncts", "dnf"):
        require(covered[role] == total[role], f"incomplete replay for {role}")
    require(matching == 18 and covered["joint"] == 42, "joint coverage")
    for role, n in total.items():
        print(role, covered[role], "/", n, "including", empty[role], "known infeasible")
    print(matching, "candidate maps also match selected records")
    data = dict(pin=PIN, scope="pure-stable-scalar-v1", obligations=rows,
                manifests=manifests, total=total, replayed=covered, infeasibleGuards=empty, z3Imports=imports())
    if check:
        require(path.read_bytes() == canonical(data), "changed inventory")
    return data


def publish(data):
    # Publish the evidence and the exact inventory as one generation.
    with TemporaryDirectory(dir=OUT) as tmp:
        staged = Path(tmp) / "inventory.json"
        staged.write_bytes(canonical(data))
        staged.replace(OUT / staged.name)


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    check = parser.parse_args().check
    data = report(check)
    if not check:
        publish(data)
