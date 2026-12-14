"""Account for every stored obligation independently of target selection."""
import ast
from collections import Counter
import subprocess

from catalog import CONSUMER, PIN, TOOL, pinned
from worker import ROOT, canonical, digest, require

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
    require(maps and len(set(map(canonical, maps))) == len(maps), "duplicate or empty domain")
    for m in maps:
        require(m and len(dict(m)) == len(m) and all(type(w) is int and w > 0
                for pair in m for w in pair), "invalid width map")
    require(sorted(maps) == sorted(p["width_map"] for p in saved), "saved domain mismatch")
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


def report(checked):
    proofs = {(r["id"], canonical(r["widths"]), r["role"]): r for r in checked}
    rows = []

    def record(r, role, m, indices, proof):
        item = dict(id=r["id"], role=role, widths=m, clauses=indices,
                    record=digest(r), status="unverified")
        if proof:
            require(proof["status"] == "replayed" and proof["statement"], "unverified evidence")
            item.update(status="replayed", statement=proof["statement"], lemma=proof["lemma"])
        rows.append(item)

    rules = pinned(TOOL / "rules.json")["rules"]
    require(len({r["id"] for r in rules}) == len(rules) == 128, "ordinary inventory")
    for r in rules:
        for role, m, indices in ordinary_rows(r):
            # A singleton DNF and its only selected clause are the very same proposition.
            proof = None
            if role != "unselected_disjuncts" and len(r["disjuncts"]) == 1:
                proof = proofs.get((r["id"], canonical(m), "dnf"))
            record(r, role, m, indices, proof)

    joint = {}
    for role, filename in [("joint", "rules"), ("candidate", "candidates")]:
        for r in pinned(TOOL / f"joint/{filename}.json")["rules"]:
            key = canonical([r[k] for k in ("id", "schema", "kind", "source", "candidate", "plan")])
            if role == "joint":
                joint[key] = r["id"]
            for m in domain(r["plan"]["guards"]["width_maps"], r["proofs"]):
                proof = proofs.get((joint.get(key), canonical(m), "joint"))
                record(r, role, m, [], proof)

    total = Counter(r["role"] for r in rows)
    require(total == dict(disjuncts=557, unselected_disjuncts=38, dnf=555,
                          joint=42, candidate=318), "wrong obligation counts")
    covered = Counter(r["role"] for r in rows if r["status"] == "replayed")
    for role, n in total.items():
        print(role, covered[role], "/", n)
    data = dict(pin=PIN, scope="pure-stable-scalar-v1", obligations=rows,
                total=total, replayed=covered, z3Imports=imports())
    (OUT / "inventory.json").write_bytes(canonical(data))
    return data


if __name__ == "__main__":
    from replay import run
    from worker import load
    run(OUT / "certificates.json", False)
    report(load(OUT / "coverage.json"))
