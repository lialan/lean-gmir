"""Optional independent comparison for the catalog's integer fact queries."""
from fact_implication import check, precond, queries
from girs import smt
from worker import require


def compare():
    original, removals = queries()
    jobs = original + removals
    backend = smt.Z3Backend(timeout_ms=10000)
    for job,result in zip(jobs,check(jobs),strict=True):
        vw,rw,p,d = job
        enc = smt.Encoder(vw,rw)
        premise = smt.z3.And(enc.fact_consistency(),precond.z3_pred(p,enc))
        failure = smt.z3.And(premise,smt.z3.Not(precond.z3_dnf(d,enc)))
        actual = backend.check(premise).status,backend.check(failure).status
        expected = {"proved":("sat","unsat"), "vacuous":("unsat","unsat"),
                    "refuted":("sat","sat")}[result["status"]]
        require(actual == expected, f"fact disagreement {job}: {actual} vs {expected}")
    print(len(jobs), "fact queries agree with the oracle")


if __name__ == "__main__":
    compare()
