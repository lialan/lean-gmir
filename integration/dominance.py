"""Exercise both consumer guard filters with Lean across the pinned proof domains."""
from catalog import TOOL, pinned
from fact_implication import check, precond
from girs import synth
from worker import canonical, require


class Implications:
    def __init__(self):
        self.results = {}

    def implies_batch(self, jobs):
        missing = {canonical(q):q for q in jobs if canonical(q) not in self.results}
        if missing:
            answers = check(list(missing.values()))
            self.results.update(zip(missing,answers,strict=True))
        return [self.results[canonical(q)]["status"] in ("proved","vacuous") for q in jobs]


def run(backend):
    client = synth.Synthesizer(backend)
    retained = {}
    for rule in pinned(TOOL/"rules.json")["rules"]:
        ds = rule["disjuncts"] + rule["unselected_disjuncts"]
        if len(ds) < 2:
            continue
        rule["disjuncts"] = ds
        for d in ds:
            d["_pred"] = tuple(precond.atom_from_json(a) for a in d["pred_json"])
        valid = [(d["_pred"],d["proofs"]) for d in ds]
        best = synth.weakest(valid,rule["vw"],backend,rule["source_json"]["w"])
        client._drop_dominated(rule)
        indices = [i for i,d in enumerate(ds) if d in rule["disjuncts"]]
        require(sorted(canonical(v) for v in best) == sorted(canonical(valid[i]) for i in indices),
                "guard filters disagree")
        retained[rule["id"]] = indices
    require(len(retained) == 9, "multi-clause population")
    return retained


if __name__ == "__main__":
    backend = Implications()
    print(run(backend), len(backend.results))
