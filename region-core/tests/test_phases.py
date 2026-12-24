"""Hand aligned two-to-one loop. Phase 1 checks routes, not induction."""
from collections import Counter
import json
import unittest

from support import execute

from support import flow, guards
from region_core import binding, contract, evidence, proofplan, schema
from region_core.alignment.plan import finish, Plan, validate
from region_core.canon import canonical, digest, RegionError
from region_core.closure import close
from region_core.discovery import discover

OLD = """
P:
  n = copy $A
  -> H
H:
  k = phi P:n T:k1
  a = phi P:0 T:a1
  c:i1 = eq k, 0
  ? c X T
T:
  a1 = add a, k
  k1 = sub k, 1
  -> H
X:
  ret a
"""
NEW = """
P:
  n = copy $A
  -> H
H:
  k = phi P:n T:k2 B:k1
  a = phi P:0 T:a2 B:a1
  c:i1 = eq k, 0
  ? c X B
B:
  a1 = add a, k
  k1 = sub k, 1
  d:i1 = eq k1, 0
  ? d H T
T:
  a2 = add a1, k1
  k2 = sub k1, 1
  -> H
X:
  ret a
"""


def proposal(events=False, omit_tail=False):
    old, new = (flow.graph(t.replace("  a1 =", "  %io\n  a1 =") if events else t, s)
                for t, s in ((OLD, "old"), (NEW, "new")))
    made = contract.build(old, new, [{}, {}], "abstract")
    pairs = [(old.index[n], new.index[n]) for n in ("P/0", "P/1", "H/0", "H/1", "H/2", "H/3", "X/0")]
    cuts, arcs = [], []
    for name, a, b, phase, role in (("P", "P", "P", "sync", "entry"), ("H", "H", "H", "sync", "header"),
                                    ("half", "H", "H", "half", "inner"), ("tail", "H", "B", "tail", "inner"),
                                    ("X", "X", "X", "sync", "exit")):
        if name == "tail" and omit_tail:
            continue
        cuts.append(dict(id=name, kind="control", role=role, phase=phase, ports=[],
                         oldPoint=["old", a, 2 if a == "H" else 0], newPoint=["new", b, 2 if b == "H" else 0]))

    def arc(start, end, left, right):
        # A phased arc keeps its guards in phaseSteps instead.
        refs = guards(old, new, left, right) if not {start, end} & {"half", "tail"} else []
        arcs.append({"id": start + end, "from": start, "to": end, "guardRefs": refs,
                     "oldRoute": dict(edges=left, steps=[len(left)]), "newRoute": dict(edges=right, steps=[len(right)]),
                     "eventRefs": dict(old=["T/0"] if events and "T@0" in left else [],
                                       new=["B/0"] if events and any(e.startswith("B@") for e in right) else [])})
    arc("P", "H", ["P@0"], ["P@0"])
    arc("H", "X", ["H@0"], ["H@0"])
    arc("H", "half", ["H@1", "T@0"], [])
    arc("half", "H", ["H@1", "T@0"], ["H@1", "B@1", "T@0"])
    if not omit_tail:
        arc("H", "tail", ["H@1", "T@0"], ["H@1"])
        arc("tail", "H", [], ["B@0"])
    doc, blocks = finish(old, new, digest(made), pairs, cuts, arcs, [],
                         dict(parent=None, alternatives=[], truncated=False, expansions=[]))
    return old, new, made, Plan(doc, blocks)


class PhaseSteps(unittest.TestCase):
    def test_two_to_one(self):
        old, new, made, plan = proposal()
        self.assertEqual(validate(plan.doc, old, new), [])
        budget = evidence.budget()
        closed = close(plan, old, new, made, budget["limits"])
        relations, _ = discover(plan, closed.regions, old, new, made, budget)
        self.assertEqual(len(relations["obligations"]), 7)
        self.assertTrue(all(o["status"] == "unresolved" for o in relations["obligations"]))
        coverage = schema.check(json.loads(canonical(closed.coverage)), "Coverage/v1")
        self.assertIn("phase-relation", binding.check_function(old, new, made, plan.doc, coverage, closed.regions))
        proof = proofplan.build(plan.doc, made, coverage, closed.regions, relations, [])
        proofplan.validate(proof, closed.regions, coverage, [])
        step = coverage["phaseSteps"][0]
        self.assertTrue(step["new"]["stationary"])
        self.assertEqual(step["new"]["visits"], [])
        self.assertEqual(len(step["old"]["visits"][-1]["incoming"]), 2)
        arcs = {a["id"]: a for a in plan.doc["arcs"]}
        for n in range(6):
            path = ["PH"] + ["Hhalf", "halfH"] * (n // 2) + ["Htail", "tailH"] * (n % 2) + ["HX"]
            for side, g in (("old", old), ("new", new)):
                run = execute(g, {"$A": n}, flow.Semantics)
                self.assertEqual(run["observed"][(0, 0)], n*(n + 1)//2)
                self.assertEqual(run["edges"], Counter(e for a in path for e in arcs[a][side + "Route"]["edges"]))
        step["new"]["visits"] = step["old"]["visits"]
        with self.assertRaisesRegex(binding.BindingError, "phaseSteps"):
            binding.check_function(old, new, made, plan.doc, coverage, closed.regions)

    def test_event_and_remainder(self):
        old, new, made, plan = proposal(events=True)
        done = close(plan, old, new, made, evidence.LIMITS)
        self.assertEqual(done.coverage["phaseSteps"][0]["old"]["visits"][-1]["events"], ["T/0"])
        plan.doc["arcs"][2]["eventRefs"]["old"] = []
        with self.assertRaisesRegex(RegionError, "eventRefs"):
            close(plan, old, new, made, evidence.LIMITS)
        with self.assertRaisesRegex(RegionError, "phi edges"):
            proposal(omit_tail=True)
