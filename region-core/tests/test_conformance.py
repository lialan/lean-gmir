"""B01 to B08, E12 to E16 and SA01 to SA07 on saved graphs."""
import json
import subprocess
import sys
import unittest

from support import CORE, closed, different_outputs, expected, flow, observe, setup, stored
import cases
from region_core import evidence
from region_core.alignment import align, validate
from region_core.canon import RegionError
from region_core.closure import close
from region_core.discovery import discover
from region_core.effects import demand
from region_core.exec import POISON
from region_core.planner import Planner


class Files(unittest.TestCase):
    def test_saved_form(self):
        for name, doc in cases.documents():
            with self.subTest(name=name):
                self.assertEqual(json.loads((cases.ROOT / name).read_text()), doc, "run conformance/cases.py")


class Benchmarks(unittest.TestCase):
    def test_values(self):
        for case, names in cases.PAIRS.items():
            want = expected(case) if case in cases.EXPECTED else {}
            for name in names:
                graphs = stored(f"{case}/{name}")
                wrong = name in want.get("differs", ())
                for r in want.get("runs", ()):
                    with self.subTest(case=case, name=name, entry=r["entry"]):
                        old, new = (observe(g, r["entry"]) for g in graphs)
                        self.assertEqual(old, r["observed"])
                        if case == "B02" and wrong:
                            # The left arm returns x. The right arm returns y or x + 2.
                            self.assertEqual(new, [0] if r["entry"]["$x"] == 0 else [5])
                        else:
                            self.assertEqual(new, want["wrong"][name] if wrong else r["observed"])

    def test_loops_of_both_forms(self):
        # E15: one analysis serves graphs with and without phi nodes.
        for case in ("B01", "B04"):
            want, = expected(case)["loops"]
            for g in stored(case + "/forms"):
                x, = g.loops
                self.assertEqual(dict(header=g.blocks[x["header"]], latches=[g.blocks[b] for b in x["latches"]],
                                      blocks=sorted(g.blocks[b] for b in x["blocks"]), exits=want["exits"]), want)
        old, new = stored("B01/forms")
        plan, _ = closed(old, new)
        cuts = [(c["role"], c["oldPoint"][1], c["newPoint"][1]) for c in plan.doc["cuts"] if c["kind"] == "control"]
        self.assertEqual(cuts, [("entry", "P", "P"), ("header", "H", "H"), ("exit", "X", "X")])
        self.assertEqual(plan.doc["coverage"], "partial")

    def test_last_write(self):
        # E14: the entry read and the final read of $A have separate sources.
        _, g = stored("B01/forms")
        first, last = g.lookup["entry/$A"], g.observed[0][0][1]
        self.assertNotEqual(first, last)
        self.assertEqual(g.value[last][0], "merge")
        self.assertEqual(g.value[last][2], "$B")
        self.assertEqual(observe(g, {"$A": 2}), [3])

    def test_demand(self):
        # E12 and E16
        sources, gaps = demand(stored("B05/forms")[0], "$R")
        self.assertIn(("entry", "$R", 0xffff0000, 1), sources)
        self.assertEqual(gaps, [])
        rows = demand(stored("B06/forms")[0], "$W", lanes=15)[0]
        for need in (("entry", "$V"), ("entry", "$W"), ("guard", "P/1!0"), ("guard", "X/0!0"), ("write", "P/2!0")):
            self.assertIn(need, [r[:2] for r in rows])
        zero = flow.graph(cases.LANES.replace("$V := 7 if $M", "$V := 7 if $M else zero").replace(
            "$W := $V if $M", "$W := $V if $M else zero"))
        self.assertNotIn(("entry", "$V"), [r[:2] for r in demand(zero, "$W", lanes=15)[0]])
        self.assertEqual(observe(zero, {"$V": [10, 20, 30, 40], "$W": [0] * 4}), [[7, 7, 0, 0]])
        # A location that stays live across the back edge keeps its first value.
        loop = flow.graph("P:\n  -> H\nH:\n  c:i1 = eq $n, 0\n  ? c X T\nT:\n  $V := 7 if $M\n  -> H\nX:\n  ret $V\n")
        self.assertIn(("entry", "$V"), [r[:2] for r in demand(loop, "$V", lanes=15)[0]])

    def test_open_effects(self):
        # E13: the gap names the place and stops a complete result.
        for name, gap in expected("B07")["gaps"].items():
            with self.subTest(name=name):
                _, done = closed(*stored("B07/" + name))
                self.assertEqual(done.coverage["status"], "partial")
                row = next(g for g in done.coverage["gaps"] if g["name"] == gap and g["blocks"] == "function")
                self.assertTrue(row["old"] or row["new"])
        g = stored("B07/entries")[0]
        self.assertEqual((g.loops, bool(g.irreducible)), ([], True))
        _, done = closed(*stored("B07/unknown_target"))
        self.assertEqual(len(done.regions), 1)
        self.assertNotIn(done.regions[0]["id"], done.failures)

    def test_different_block_counts(self):
        for name in ("trampoline", "rewrite"):
            old, new = stored("B08/" + name)
            self.assertNotEqual(len(old.blocks), len(new.blocks))
            plan, _ = closed(old, new)
            self.assertEqual([c["role"] for c in plan.doc["cuts"] if c["kind"] == "control"], expected("B08")["cuts"])
            self.assertIn(2, [len(a["newRoute"]["edges"]) for a in plan.doc["arcs"]])
            self.assertEqual(plan.doc["gaps"], [])


class Alignment(unittest.TestCase):
    def shape(self, old, new, names=({}, {})):
        """Cuts and ports with every id translated to its original name."""
        plan, done = closed(old, new)
        back = [{v: k for k, v in t.items()} for t in names]

        def origin(x, s):
            a, _, b = x.partition("#")
            return back[s].get(a, a) + "#" + b
        cuts = [(c["role"], c["oldPoint"][1], c["newPoint"][1]) for c in plan.doc["cuts"] if c["kind"] == "control"]
        ports = {(origin(p["oldRead"]["def"], 0), origin(p["newRead"]["def"], 1), p["view"])
                 for c in plan.doc["cuts"] for p in c["ports"]}
        return cuts, ports, len(done.regions)

    def test_sa01_renaming(self):
        for name, regions in (("SA01/chain", 1), ("SA01/count_mask", 3), ("B08/rewrite", 2)):
            old, new = stored(name)
            base = self.shape(old, new)
            self.assertEqual(base[2], regions)
            a, left = flow.rename(old.doc)
            b, right = flow.rename(new.doc)
            self.assertEqual(self.shape(flow.load(a), new, (left, {})), base, name)
            self.assertEqual(self.shape(old, flow.load(b), ({}, right)), base, name)
            self.assertEqual(self.shape(flow.load(a), flow.load(b), (left, right)), base, name)

    def test_sa01_interleaved(self):
        _, done = closed(*stored("SA01/interleaved"))
        a, b = ({i for lo, hi in r["source"]["coveredIds"] for i in range(lo, hi)} for r in done.regions)
        self.assertFalse(a & b)

    def test_sa02_guards(self):
        for name in ("inverted", "wrong"):
            old, new = stored("SA02/" + name)
            made, used, plans = setup(old, new)
            self.assertEqual(len(plans), 2)
            passed = []
            for p in plans:
                done = close(p, old, new, made, used["limits"])
                self.assertTrue(all(a["guardRefs"] for a in p.doc["arcs"]))
                self.assertEqual(p.doc["gaps"], [])
                bad = [r for r in done.regions if r["id"] in done.failures or different_outputs(done.statements[r["id"]]["dag"])]
                if not bad:
                    passed.append({g["view"] for a in p.doc["arcs"] for g in a["guardRefs"]})
            # A swapped branch passes only with the complement of its condition, never by its shape.
            self.assertEqual(passed, [{"not"}] if name == "inverted" else [])

    def test_poison_is_local_to_a_loop_iteration(self):
        # Poison in the second iteration cannot hide a difference in the first.
        def refines(source, target):
            return source == POISON or source == target

        old, new = (0, POISON), (1, 1)
        self.assertEqual([refines(x, y) for x, y in zip(old, new, strict=True)], [False, True])
        self.assertTrue(refines("poison", 7))
        self.assertFalse(refines(1, "poison"))
        self.assertFalse(refines(0, 1))
        self.assertTrue(refines(1, 1))

    def test_sa03_choices(self):
        old, new = stored("SA03/repeated")
        made, _, plans = setup(old, new)
        self.assertGreater(len(plans), 1)
        self.assertTrue(plans[0].doc["alternatives"])
        small = align(old, new, made, None, evidence.budget(maxAlignments=1))
        self.assertTrue(small[0].doc["truncated"])
        self.assertEqual(len(small[0].doc["arcs"]), len(plans[0].doc["arcs"]))
        old, new = stored("SA03/split")
        plan, done = closed(old, new)
        self.assertEqual((plan.doc["gaps"], done.regions), ([], []))
        self.assertEqual({len(a["newRoute"]["edges"]) for a in plan.doc["arcs"]}, {1, 3})

    def test_sa04_discovery_alone(self):
        """A fixed plan is enough for discovery."""
        needs = {}
        for name in ("SA01/chain", "SA04/two_consumers", "SA04/suffix"):
            old, new = stored(name)
            made, used, plans = setup(old, new)
            done = close(plans[0], old, new, made, used["limits"])
            relations, _ = discover(plans[0], done.regions, old, new, made, used)
            needs[name] = [x["evidence"] for b in relations["boundaries"] for x in b["requires"]]
            offers = [x for b in relations["boundaries"] for x in b["offers"]]
            self.assertTrue(offers)
            self.assertEqual({x["status"] for x in offers}, {"unresolved"})
        self.assertEqual([len(v) for v in needs.values()], [1, 2, 1])
        code = ("import sys; sys.path.insert(0, sys.argv[1]); import region_core.discovery; "
                "print([m for m in sys.modules if 'alignment' in m or 'planner' in m])")
        self.assertEqual(self.isolated(code), "[]")

    def isolated(self, code):
        return subprocess.run([sys.executable, "-S", "-I", "-c", code, str(CORE / "python")], capture_output=True,
                              text=True, check=True).stdout.strip()

    def test_e23_imports(self):
        for name, others in (("alignment", ("discovery", "planner")), ("discovery", ("alignment", "planner")),
                             ("graph.model", ("alignment", "discovery", "planner", "closure"))):
            code = (f"import sys; sys.path.insert(0, sys.argv[1]); import region_core.{name}; "
                    f"print([m for m in sys.modules if m.startswith({tuple('region_core.' + o for o in others)!r}) or "
                    "'integration' in str(getattr(sys.modules[m], '__file__', ''))])")
            self.assertEqual(self.isolated(code), "[]")

    def test_sa05_names(self):
        old, new = stored("SA05/names")
        _, done = closed(old, new)
        self.assertTrue(different_outputs(done.statements[done.regions[0]["id"]]["dag"]))
        _, done = closed(*stored("SA05/conditional"))
        self.assertEqual(len(done.regions), 1)
        self.assertEqual(done.regions[0]["source"]["coveredIds"], [])
        self.assertTrue(different_outputs(done.statements[done.regions[0]["id"]]["dag"]))

    def plan_by_hand(self, steps):
        """Old takes the loop twice while new takes it once.

        The steps before and after the loop stay those of the search.
        """
        old, new = stored("SA06/substep")
        made, _, plans = setup(old, new)
        doc = json.loads(json.dumps(plans[0].doc))
        cuts = {c["role"]: c for c in doc["cuts"]}
        half = dict(cuts["header"], id="half", phase="half")
        cycle = next(a for a in doc["arcs"] if a["from"] == a["to"])
        route = {k: dict(cycle[k], steps=[len(cycle[k]["edges"])]) for k in ("oldRoute", "newRoute")}
        still = dict(edges=[], steps=[0])

        def arc(a, b, left, right):
            return {"id": a + b + str(len(doc["arcs"])), "from": a, "to": b, "oldRoute": left, "newRoute": right,
                    "guardRefs": [], "eventRefs": dict(old=["T/0"] if left is not still else [],
                                                       new=["T/0"] if right is not still else [])}
        head = cuts["header"]["id"]
        arcs = [arc(a, b, route["oldRoute"] if x else still, route["newRoute"] if y else still)
                for a, b, x, y in ((head, "half", *steps[0]), ("half", head, *steps[1]))]
        doc["cuts"].append(half)
        doc["arcs"] = arcs + [a for a in doc["arcs"] if a is not cycle]
        doc["pairCoverage"] = [dict(cut=c["id"], arcRefs=[a["id"] for a in doc["arcs"] if a["from"] == c["id"]],
                                    excludedPairs=[]) for c in doc["cuts"]]
        doc["gaps"] = [dict(name="phase-relation", blocks="composition", old=a["from"], new=a["to"]) for a in arcs]
        doc["coverage"] = "partial"
        return doc, old, new

    def test_sa06_one_sided_steps(self):
        doc, old, new = self.plan_by_hand([(1, 0), (1, 1)])
        self.assertEqual(validate(doc, old, new), [])
        self.assertEqual(doc["arcs"][0]["eventRefs"], dict(old=["T/0"], new=[]))
        doc, old, new = self.plan_by_hand([(1, 0), (1, 0)])
        self.assertEqual(validate(doc, old, new), [1])
        doc, old, new = self.plan_by_hand([(0, 0), (0, 0)])
        with self.assertRaisesRegex(RegionError, "stand still"):
            validate(doc, old, new)
        doc, old, new = self.plan_by_hand([(1, 0), (1, 1)])
        # The route ends at its second arrival, so it must arrive twice.
        route = doc["arcs"][0]["oldRoute"]
        doc["arcs"][0]["oldRoute"] = dict(route, stopHit=2)
        with self.assertRaisesRegex(RegionError, "stopHit"):
            validate(doc, old, new)
        doc["arcs"][0].update(oldRoute=dict(edges=2 * route["edges"], steps=[2 * len(route["edges"])], stopHit=2),
                              eventRefs=dict(old=["T/0", "T/0"], new=[]))
        validate(doc, old, new)
        doc["arcs"][0]["oldRoute"] = dict(doc["arcs"][0]["oldRoute"], edges=["P@0", "P@0"])
        with self.assertRaisesRegex(RegionError, "not connected"):
            validate(doc, old, new)

    def test_sa07_structure_alone(self):
        """The second consumer sees high bits that the suffix alone masks out."""
        for name, mismatch in (("SA01/chain", False), ("SA04/two_consumers", True), ("SA04/suffix", True)):
            old, new = stored(name)
            made, used, plans = setup(old, new)
            done = close(plans[0], old, new, made, used["limits"])
            self.assertFalse(done.failures)
            self.assertEqual(any(different_outputs(x["dag"]) for x in done.statements.values()), mismatch, name)
            relations, _ = discover(plans[0], done.regions, old, new, made, used)
            rows = [x for b in relations["boundaries"] for x in b["candidates"]]
            self.assertTrue(all(x["status"] == "unresolved" for x in rows))


class Planning(unittest.TestCase):
    def test_one_expansion(self):
        # Section 6.3: the suffix hides the difference of the two values.
        old, new = stored("SA04/suffix")
        made, used, plans = setup(old, new)
        drive = Planner(old, new, made, used, plans)
        drive.prepare()
        region, = drive.closed.regions
        self.assertTrue(different_outputs(drive.closed.statements[region["id"]]["dag"]))
        release = drive.wider(region)
        self.assertTrue(release)
        drive.retry(release, drive.plan)
        self.assertFalse(drive.closed.failures)
        self.assertEqual([different_outputs(x["dag"]) for x in drive.closed.statements.values()], [[]])
        self.assertNotEqual(drive.plan.doc["id"], plans[0].doc["id"])
        self.assertEqual(drive.plan.doc["parent"], plans[0].doc["id"])

    def test_spent_budget(self):
        old, new = stored("SA04/suffix")
        made, _, _ = setup(old, new)
        used = evidence.budget(maxExpansions=1)
        drive = Planner(old, new, made, used, align(old, new, made, None, used))
        drive.prepare()
        region, = drive.closed.regions
        self.assertTrue(drive.wider(region))
        # A local difference remains inconclusive after the last expansion.
        drive.expansions = used["maxExpansions"]
        self.assertEqual(drive.settle(region, "REFUTED"), ("UNKNOWN", "local-counterexample"))
        self.assertEqual(drive.expansions, used["maxExpansions"])


if __name__ == "__main__":
    unittest.main()
