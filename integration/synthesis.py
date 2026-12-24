"""Replay scalar preconditions over the pinned ordinary clause domains."""
import argparse
from collections import Counter
import sys

from catalog import TOOL, ordinary, pinned
from coverage_report import OUT, domain, impossible_guard
from history import run
from worker import canonical, checked_registry, digest, require

sys.path.insert(0, str(TOOL))
from girs import precond, synth


def prepare(rules):
    cases = []
    for r in rules:
        for role in ("disjuncts","unselected_disjuncts"):
            for i, clause in enumerate(r[role]):
                maps = domain(clause["width_maps"], clause["proofs"])
                dags = [ordinary(r,dict(m),clause=clause) for m in maps]
                pred = precond.canonical_pred(precond.atom_from_json(a) for a in clause["pred_json"])
                cases.append(dict(id=r["id"], role=role, index=i, pred=pred, dags=dags,
                                  schedules=synth.rule_schedules(r,maps)))
    return cases


def solve(cases):
    # Index the exact guarded registry statements by bare DAG and consumer
    # predicate. Do not apply catalog-specific translations to guessed atoms.
    jobs, key = [], {}
    for case in cases:
        for dag in case["dags"]:
            bare = dict(dag, guard=["true"])
            k = canonical(bare), case["pred"]
            if k in key:
                require(jobs[key[k]]["dag"] == dag, "ambiguous predicate")
            else:
                key[k] = len(jobs)
                jobs.append(dict(dag=dag))

    return jobs, key


def search(case, key, certs):
    """Recover only a catalog predicate proved on every width map of this clause."""
    proofs = []
    for dag in case["dags"]:
        index = key.get((canonical(dict(dag, guard=["true"])), case["pred"]))
        if index is None or certs[index]["status"] != "proved":
            return dict(recovered=False, proofs=[])
        require(canonical(certs[index]["dag"]) == canonical(dag), "wrong guarded statement")
        proofs.append(index)
    return dict(recovered=bool(proofs), proofs=proofs)


def report(registry, database=":memory:"):
    cases = prepare(pinned(TOOL/"rules.json")["rules"])
    require(len(cases) == 139 and len({c["id"] for c in cases}) == 128 and
            sum(len(c["dags"]) for c in cases) == 595, "changed ordinary search domain")
    jobs, key = solve(cases)
    certs, counts = run(database,jobs,registry,1)
    rows = []
    for case in cases:
        row = dict(**case, **search(case,key,certs))
        row["schedules"] = [sorted(m.items()) for _,_,_,m in case["schedules"]]
        row["infeasible"] = list(map(impossible_guard, case["dags"]))
        rows.append(row)
    summary = dict(clauses=len(rows), infeasibleClauses=sum(all(r["infeasible"]) for r in rows),
                   infeasibleMaps=sum(sum(r["infeasible"]) for r in rows),
                   certificates=Counter(c["status"] for c in certs),
                   recovered=sum(r["recovered"] for r in rows))
    require(summary["recovered"] == len(cases), "lost catalog precondition")
    return dict(cases=rows, certificates=certs, summary=summary), counts


def validate(saved, registry):
    regenerated, _ = report(registry)
    require(saved == canonical(regenerated), "changed precondition replay")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    path = OUT/"synthesis.json"
    if parser.parse_args().check:
        validate(path.read_bytes(), checked_registry())
    else:
        path.unlink(missing_ok=True)
        data, counts = report(checked_registry(), OUT/"synthesis.sqlite3")
        path.write_bytes(canonical(data))
        print(data["summary"], counts, digest(data))
