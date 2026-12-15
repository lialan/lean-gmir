"""Replay scalar precondition search over the pinned ordinary clause domains."""
import argparse
from collections import Counter
from types import SimpleNamespace
import sys

from catalog import TOOL, ordinary, pinned
from coverage_report import OUT, domain, trials, witnesses
from history import run
from replay import sample
from worker import call, canonical, checked_registry, digest, require

sys.path.insert(0, str(TOOL))
from girs import ir, precond, synth, valuefacts


def prepare(rules):
    cases = []
    for r in rules:
        for role in ("disjuncts","unselected_disjuncts"):
            for i, clause in enumerate(r[role]):
                maps = domain(clause["width_maps"], clause["proofs"])
                dags = [ordinary(r,dict(m),clause=clause) for m in maps]
                pred = precond.canonical_pred(precond.atom_from_json(a) for a in clause["pred_json"])
                cases.append(dict(id=r["id"], role=role, index=i, pred=pred, dags=dags,
                                  constants=tuple(r.get("const_vars", ())),
                                  schedules=synth.rule_schedules(r,maps)))
    witnesses([(c,c["dags"]) for c in cases])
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
                jobs.append(dict(dag=dag,samples=[]))

    # One unconditional counterexample per clause is enough to seed CEGIS.
    # Retain exact input masks so predicates on the same facts can reuse it.
    for case in cases:
        if not case["pred"]:
            continue
        for dag in case["dags"]:
            bare = dict(dag, guard=["true"])
            k = canonical(bare), ()
            if k in key:
                break
            ws = bare["inputs"]
            samples = [[sample(w,x,~x,x) for w,x in zip(ws,xs,strict=True)]
                       for xs in trials(bare)]
            reply, = call("evalBatch",[dict(dag=bare,samples=samples)])
            bad = next((s for s,row in zip(samples,reply["rows"],strict=True)
                        if not row["refines"]), None)
            if bad is not None:
                key[k] = len(jobs)
                jobs.append(dict(dag=bare,samples=[bad]))
                break
    return jobs, key


def facts(witness, src, widths, constants):
    # The pinned constant recipes use only total integer operations. Reject
    # inexact bindings before sharing a negative sample with the search.
    kinds = ir.var_kinds(src)
    result = []
    for i, ((x,z,o), w) in enumerate(zip(witness,widths,strict=True)):
        f = (int(z,16),int(o,16),x != "poison")
        if i in constants:
            require(f[2] and f[1] == int(x,16) <= ir.mask(w) and
                    f[0] == ir.mask(w) ^ f[1], "inexact constant")
        if kinds.get(i) == "f" and f[2]:
            f = valuefacts.concrete(f,int(x,16),w)
        result.append(f)
    return result


def search(case, key, certs, limits=None):
    schedules = case["schedules"]
    constants = case["constants"]
    training = next((i for i,w in enumerate(case["witnesses"]) if w is not None), None)
    if training is None:
        return dict(recovered=False,valid=[],stats={},infeasible=True)
    used = []
    statements = [canonical(dict(d, guard=["true"])) for d in case["dags"]]
    negatives = []
    for statement, (src, _, vw, _) in zip(statements,schedules,strict=True):
        n = key.get((statement, ()))
        if n is not None and certs[n]["status"] == "refuted":
            require(canonical(certs[n]["dag"]) == statement, "wrong counterexample")
            negatives.append((n, facts(certs[n]["witness"],src,vw,constants), vw, src[1]))

    def check(request, dnf, backend, const_vars):
        require(request == schedules and const_vars == constants, "changed schedules")
        p, = dnf
        backend.calls += 1
        for n, f, vw, rw in negatives:
            if precond.eval_pred(p,f,vw,rw):
                used.append(n)
                return "invalid", (vw,f,rw)
        pred = precond.canonical_pred(p)
        proofs = []
        for statement in statements:
            index = key.get((statement,pred))
            if index is not None and certs[index]["status"] == "proved":
                proofs.append(index)
        return ("valid",proofs) if len(proofs) == len(schedules) else ("unknown",None)

    src, tgt, widths, _ = schedules[training]
    training_facts = facts(case["witnesses"][training],src,widths,constants)
    require(precond.eval_pred(case["pred"],training_facts,widths,src[1]), "training guard")
    valid, stats = synth.synthesize_precondition(
        src, tgt, widths, training_facts, schedules,
        SimpleNamespace(calls=0), limits or synth.SynthLimits(), const_vars=constants, verify_fn=check)
    valid = [(precond.canonical_pred(p),proofs) for p,proofs in valid]
    return dict(recovered=any(p == case["pred"] for p,_ in valid), valid=valid,
                stats=stats, feedback=used, infeasible=False)


def report(registry, database=":memory:"):
    cases = prepare(pinned(TOOL/"rules.json")["rules"])
    require(len(cases) == 139 and len({c["id"] for c in cases}) == 128 and
            sum(len(c["dags"]) for c in cases) == 595, "changed ordinary search domain")
    jobs, key = solve(cases)
    certs, counts = run(database,jobs,registry,1)
    rows = []
    totals, retries = Counter(), Counter()
    for case in cases:
        result = search(case,key,certs)
        totals.update(result["stats"])
        row = dict(**case,**result)
        row["schedules"] = [sorted(m.items()) for _,_,_,m in case["schedules"]]
        if result["stats"].get("budget_exhausted"):
            # Retry every exhausted search, irrespective of which guards it found.
            n = result["stats"]["atoms"]
            limits = synth.SynthLimits(max_solver_calls=1 + n + n*(n-1)//2)
            retry = search(case,key,certs,limits)
            retries.update(retry["stats"])
            row["retry"] = retry
        rows.append(row)
    summary = dict(clauses=len(rows), infeasibleClauses=sum(r["infeasible"] for r in rows),
                   infeasibleMaps=sum(r["witnesses"].count(None) for r in rows),
                   certificates=Counter(c["status"] for c in certs),
                   recovered=sum(r["recovered"] for r in rows),
                   afterRetry=sum(r.get("retry",r)["recovered"] for r in rows),
                   totals=totals, retries=retries)
    require(summary["afterRetry"] == len(cases), "lost catalog precondition")
    return dict(cases=rows, certificates=certs, summary=summary), counts


def validate(saved, registry):
    regenerated, _ = report(registry)
    require(saved == canonical(regenerated), "changed precondition search")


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
