"""Paths and loaders of the public tests. No file here needs a MIR parser."""
import json
from pathlib import Path
import sys

CORE = Path(__file__).resolve().parents[1]
for p in ("conformance", "python"):
    if str(CORE / p) not in sys.path:
        sys.path.insert(0, str(CORE / p))

import flow  # noqa: E402
from region_core import binding, contract, evidence, proofplan  # noqa: E402
from region_core.alignment import align  # noqa: E402
from region_core.binding.audit import check_loops  # noqa: E402
from region_core.canon import RegionError, canonical, digest  # noqa: E402
from region_core.closure import close  # noqa: E402
from region_core.discovery import discover  # noqa: E402
from region_core.graph.model import Graph, load  # noqa: E402


def stored(name):
    """Load one saved pair of graphs."""
    return [load(json.loads((CORE / "conformance" / f"{name}.{side}.json").read_text())) for side in ("old", "new")]


def expected(case):
    return json.loads((CORE / "conformance" / case / "expected.json").read_text())


def abstract_contract(old, new):
    """Only the graph interface is needed for abstract operations with no MIR stage."""
    return dict(contract.interface(old, new), semanticProfile="abstract",
                profiles={s: digest(dict(side=s)) for s in ("old", "new")},
                targetCompatibility=contract.target([{}, {}]))


def setup(old, new, *, budget=None, **kw):
    """Align one pair with abstract profiles and the default budget."""
    used = budget or evidence.budget()
    made = abstract_contract(old, new)
    return made, used, align(old, new, made, None, used, **kw)


def closed(old, new, k=0, **kw):
    made, used, plans = setup(old, new, **kw)
    return plans[k], close(plans[k], old, new, made, used["limits"])


def execute(graph, state, semantics):
    from region_core import exec as execution
    token = execution._entry.set(canonical(state))
    try:
        return execution.run(graph, state, semantics)
    finally:
        execution._entry.reset(token)


def observe(graph, entry):
    state = {k: tuple(v) if isinstance(v, list) else v for k, v in entry.items()}
    result = execute(graph, state, flow.Semantics)
    return [list(v) if isinstance(v, tuple) else v for _, v in sorted((result["observed"] or {}).items())]


class Syntax:
    """Any injective text serves the abstract operations."""
    literal = staticmethod(lambda ty, bits: f"{ty} {bits}")
    render = staticmethod(lambda op, flags, args: " ".join([op, *flags, *args]))


def different_outputs(dag):
    """Compare expression trees of the abstract fixtures after their local identities.

    A mismatch is an obligation in the test, never a semantic verdict.
    """
    nodes = []

    def read(r):
        if r[0] == "lit":
            return int(r[2], 16)
        return nodes[r[1]] if r[0] == "n" else tuple(r)

    for op, flags, types, args in dag["nodes"]:
        assert not flags and len(types) == 1
        op = op.removeprefix("G_").lower()
        a, *rest = map(read, args)
        if op == "copy" or op == "add" and rest == [0]:
            term = a
        elif op == "xor" and types == ["i1"] and rest == [1]:
            term = ("not", a)
        elif op == "and" and isinstance(a, tuple) and a[0] == "and" and isinstance(a[2], int) and isinstance(rest[0], int):
            term = ("and", a[1], a[2] & rest[0])
        else:
            term = (op, a, *rest)
        nodes.append(term)
    return [k for k, (x, y) in enumerate(dag["outputs"]) if read(x) != read(y)]


class Verdict:
    """Every answer of the checker about one pair of graphs."""

    def __init__(self, old, new, edit=None):
        self.contract, used, plans = setup(old, new)
        self.plan = plans[0]
        done = close(self.plan, old, new, self.contract, used["limits"])
        self.coverage = json.loads(canonical(done.coverage))
        self.regions = json.loads(canonical(done.regions))
        if edit:
            edit(self.coverage)
        self.gaps = binding.check_function(old, new, self.contract, self.plan.doc, self.coverage, self.regions)
        relation = binding.relate(old, new, self.plan.doc, self.coverage)
        self.good, self.bad = [], []
        for r in self.regions:
            dag = done.statements[r["id"]]["dag"]
            row = dict(inputs=r["entry"]["inputs"], outputs=r["exits"][0]["outputs"], frame=r["frame"], dag=dag,
                       semanticExtensions=[])
            binding.check_binding(old, new, self.contract, relation, r, row, Syntax)
            (self.bad if different_outputs(dag) else self.good).append(r)
        self.status = self.coverage["status"]
        self.relations, _ = discover(self.plan, self.regions, old, new, self.contract, used)
        self.proof = proofplan.build(self.plan.doc, self.contract, self.coverage, self.regions, self.relations, [])
        proofplan.validate(self.proof, self.regions, self.coverage, [], self.relations)
        check_loops((old, new), self.regions, self.relations["obligations"])


def guards(old, new, left, right):
    """The guardRefs that the branches on two routes need, step by step."""
    tables = [{e["id"]: e["condition"] for e in g.doc["edges"]} for g in (old, new)]
    rows = zip(*([x for x in route if t[x]] for t, route in zip(tables, (left, right))), strict=True)
    return [dict(old=a, new=b, view="same" if tables[0][a]["when"] == tables[1][b]["when"] else "not") for a, b in rows]


def verdict(old, new):
    return Verdict(old, new)


def bind(old, new, edit):
    """Run the checker on coverage evidence that `edit` changed."""
    return Verdict(old, new, edit)


__all__ = ["CORE", "Graph", "RegionError", "bind", "closed", "expected", "flow", "guards", "load", "observe", "setup", "stored", "verdict"]
