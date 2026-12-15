"""Replay scalar precondition search over the pinned integer clause domains."""
from collections import Counter
from types import SimpleNamespace
import sys

from catalog import TOOL, ordinary, pinned
from coverage_report import OUT, domain, trials, witnesses
from history import run
from replay import sample
from worker import call, canonical, checked_registry, digest, require

sys.path.insert(0, str(TOOL))
from girs import ir, ops, precond, synth


def prepare(rules):
    cases = []
    for r in rules:
        operators = (ops.parse(n[0])[0] for side in ("source_json","replacement_json")
                     for n in ir.nodes(ir.from_json(r[side])))
        if r.get("const_vars") or any(op.fp_operand or op.fp_result for op in operators):
            continue
        for role in ("disjuncts","unselected_disjuncts"):
            for i, clause in enumerate(r[role]):
                maps = domain(clause["width_maps"], clause["proofs"])
                dags = [ordinary(r,dict(m),clause=clause) for m in maps]
                pred = precond.canonical_pred(precond.atom_from_json(a) for a in clause["pred_json"])
                cases.append(dict(id=r["id"], role=role, index=i, pred=pred, dags=dags,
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


def facts(witness):
    return [(int(z,16),int(o,16),x != "poison") for x,z,o in witness]


def search(case, key, certs, limits=None):
    schedules = case["schedules"]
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
            negatives.append((n, facts(certs[n]["witness"]), vw, src[1]))

    def check(request, dnf, backend, const_vars):
        require(request == schedules and not const_vars, "changed schedules")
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
    valid, stats = synth.synthesize_precondition(
        src, tgt, widths, facts(case["witnesses"][training]), schedules,
        SimpleNamespace(calls=0), limits or synth.SynthLimits(), verify_fn=check)
    valid = [(precond.canonical_pred(p),proofs) for p,proofs in valid]
    return dict(recovered=any(p == case["pred"] for p,_ in valid), valid=valid,
                stats=stats, feedback=used, infeasible=False)


def report(registry, database=":memory:"):
    cases = prepare(pinned(TOOL/"rules.json")["rules"])
    require(len(cases) == 130 and len({c["id"] for c in cases}) == 119 and
            sum(len(c["dags"]) for c in cases) == 564, "changed integer search domain")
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
    summary = dict(clauses=len(rows), infeasible=sum(r["infeasible"] for r in rows),
                   recovered=sum(r["recovered"] for r in rows),
                   afterRetry=sum(r.get("retry",r)["recovered"] for r in rows),
                   totals=totals, retries=retries)
    return dict(cases=rows, certificates=certs, summary=summary), counts


if __name__ == "__main__":
    path = OUT/"synthesis.json"
    path.unlink(missing_ok=True)
    data, counts = report(checked_registry(), OUT/"synthesis.sqlite3")
    path.write_bytes(canonical(data))
    print(data["summary"], counts, digest(data))
