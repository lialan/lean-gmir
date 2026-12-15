"""Optional independent comparison for the catalog's fact queries."""
from dominance import Implications, rules, run
from fact_implication import check, fp, precond, queries
from girs import smt
from worker import canonical, require


def compare():
    original, removals, _ = queries()
    jobs = original + removals
    jobs += [([w],w,p,[q]) for w in [16,32,64] for p,q in [
        ([("fpintegral",0)],[("fpclass",0,504)]),
        ([("fpclass",0,264)],[("fpclass",0,504)]),
        ([("fpclass",0,264)],[("fpintegral",0)])]]
    atoms = [("is_"+key,0) for key in fp.LITERALS] + [("finv",0), ("msb",("O",0))]
    jobs += [([w],w,[a],[[b]]) for w in fp.FORMATS for a in atoms for b in atoms]
    jobs += [([4],4,[a],[[b]]) for a,b in [(("nofpe",0),("msb",("O",0))),
                                           (("msb",("O",0)),("nofpe",0))]]
    bounds = [("fprange",0,s,b) for s in (False,True) for b in (8,16,32,64)]
    jobs += [([w],w,[a],[[b]]) for w in [16,32,64] for a in bounds for b in bounds]
    class Capture(Implications):
        def implies_batch(self, batch):
            comparisons.update((canonical(q),q) for q in batch)
            return super().implies_batch(batch)

    comparisons = {}
    capture = Capture()
    run(capture)
    rules(capture)
    jobs.extend(comparisons.values())
    backend = smt.Z3Backend(timeout_ms=10000)
    for job,result in zip(jobs,check(jobs),strict=True):
        vw,rw,p,d = job
        premise,conclusion = precond.fact_query(p,d,vw,rw)
        failure = smt.z3.And(premise,smt.z3.Not(conclusion))
        actual = backend.check(premise).status,backend.check(failure).status
        expected = {"proved":("sat","unsat"), "vacuous":("unsat","unsat"),
                    "refuted":("sat","sat")}[result["status"]]
        require(actual == expected, f"fact disagreement {job}: {actual} vs {expected}")
    print(len(jobs), "fact queries agree with the oracle")


if __name__ == "__main__":
    compare()
