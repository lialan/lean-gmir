"""Regressions of the Phase 01 audit on abstract graphs."""
import unittest

from unittest import mock

from support import bind, execute, flow, load, observe, setup, verdict
from region_core import contract
from region_core.alignment import matching, plan
from region_core.binding.audit import erased
from region_core.canon import InvalidProgram, RegionError
from region_core.effects import demand, observed_entries
from region_core.graph import relate
from region_core.graph.relate import pairs_of

MASKED = """
P:
  $A := 7{guard}
  a = and $X, 255
  b = and a, 15
  ret $A, b
"""
MASKED_NEW = MASKED.replace("  a = and $X, 255\n", "").replace("and a,", "and $X,")


def graphs(old, new):
    return flow.graph(old, "old"), flow.graph(new, "new")


def write(form, before="", after=""):
    return f"P:\n{before}  $A{form}\n{after}  ret $A\n"


class ConditionalWrites(unittest.TestCase):
    """P0-1. The form of a write is part of its meaning."""

    def test_reported_case(self):
        old, new = graphs(MASKED.format(guard=" if $M lanes 3"), MASKED_NEW.format(guard=" lanes 3"))
        entry = {"$A": [10, 20, 30, 40], "$M": 0, "$X": 19}
        self.assertEqual(observe(old, entry), [[10, 20, 30, 40], 3])
        self.assertEqual(observe(new, entry), [[7, 7, 30, 40], 3])
        done = verdict(old, new)
        self.assertEqual(done.status, "partial")
        self.assertIn("unpaired-write", done.gaps)
        # The unrelated simplification keeps its own provable statement.
        self.assertEqual([r for r in done.good if r["source"]["coveredIds"]], done.good)
        self.assertEqual(len(done.good), 1)

    def test_each_different_form(self):
        rows = dict(
            removed=(" := 7 if $M", " := 7"), inserted=(" := 7", " := 7 if $M"),
            other_guard=(" := 7 if $M", " := 7 if $N"), other_value=(" := 7 if $M", " := 8 if $M"),
            policy=(" := 7 if $M", " := 7 if $M else zero"), zero=(" := 7 if $M else zero", " := 7 if $M"),
            unknown=(" := 7 if $M", " := 7 if $M else unknown"),
            lanes=(" := 7 lanes 3", " := 7 lanes 5"), all_lanes=(" := 7 lanes 3", " := 7"),
            guarded_lanes=(" := 7 if $M lanes 3", " := 7 if $M lanes 1"),
            low_bits=("[0:16] := 7", "[8:16] := 7"), width=("[0:16] := 7", "[0:8] := 7"), all_bits=("[0:16] := 7", " := 7"))
        for name, forms in rows.items():
            with self.subTest(name=name):
                done = verdict(*graphs(*(write(f) for f in forms)))
                self.assertTrue(done.bad or done.gaps, "the difference has no obligation")
                if done.status == "complete":
                    self.assertTrue(done.bad)

    def test_guard_definitions(self):
        forms = ("  g = and $M, 3\n", "  g = and $M, 5\n"), ("  g = xor $M, 0\n", "  g = xor $M, 15\n")
        for before in forms:
            done = verdict(*graphs(*(write(" := 7 if g", b) for b in before)))
            self.assertTrue(done.bad)
            uses = [u for r in done.regions for u in r["exits"][0]["outputs"][0]["uses"]]
            self.assertEqual([(u["kind"], u["index"]) for u in uses], [("write", 1)])

    def test_equal_writes_stay_complete(self):
        for form in (" := 7", " := 7 if $M", " := 7 if $M lanes 3", "[0:16] := 7 if $M", " := 7 if $M else zero"):
            done = verdict(*graphs(write(form), write(form)))
            self.assertEqual((done.status, done.regions), ("complete", []), form)
        # A simplification of the guard is an ordinary obligation.
        old, new = graphs(write(" := 7 if g", "  a = and $M, 255\n  g = and a, 15\n"), write(" := 7 if g", "  g = and $M, 15\n"))
        done = verdict(old, new)
        self.assertEqual((done.status, len(done.good), done.bad), ("complete", 1, []))

    def test_old_destination(self):
        """The kept lanes come from the old value, so a change there matters."""
        # Both initial writes read an entry register, even when the write is dead.
        # Use disjoint storage so the contract can rule out aliasing.
        left, right = "  $A := $vgpr0\n", "  $A := $vgpr1\n"
        done = verdict(*graphs(write(" := 7 if $M", left), write(" := 7 if $M", right)))
        self.assertTrue(done.bad)
        # Every lane is written or cleared here, so the old value is dead.
        done = verdict(*graphs(write(" := 7 if $M else zero", left), write(" := 7 if $M else zero", right)))
        self.assertEqual((done.status, done.bad), ("complete", []))

    def test_unknown_inputs_of_dead_writes(self):
        """Overwriting every lane kills the destination value but keeps both entry reads."""
        form = " := 7 if $M else zero"
        done = verdict(*graphs(write(form, "  $A := $X\n"), write(form, "  $A := $Y\n")))
        self.assertEqual(contract.register_overlap(done.contract), ("$X", "$Y"))
        self.assertEqual((done.status, done.gaps, done.bad), ("partial", ["register-overlap"], []))

    def test_mask_restoration(self):
        text = "P:\n  $S := $M\n  $M := 3\n  $V := 7 if $M\n  $M := {}\n  $W := 9 if $M\n  ret $V, $W\n"
        same = verdict(*graphs(text.format("$S"), text.format("$S")))
        self.assertEqual((same.status, same.regions), ("complete", []))
        self.assertTrue(verdict(*graphs(text.format("$S"), text.format("3"))).bad)

    def test_malformed_ranges(self):
        for form in ("[0:0] := 7", "[30:16] := 7"):
            with self.assertRaisesRegex(RegionError, "bitRange"):
                flow.graph(write(form, "  $A := $X\n"))

    def test_each_write_reads_an_earlier_definition(self):
        """A full write leaves no value of its own, so its reads need their own check."""
        late = "  v = and $X, 255\n"
        for form in (" := v", " := 7 if v", " := v lanes 3", "[0:32] := v"):
            with self.subTest(form):
                flow.graph(write(form, late))
                # A later write can hide the value. The program is still malformed.
                for rest in ("", "  $A := 1\n"):
                    with self.assertRaisesRegex(InvalidProgram, "definition after its use"):
                        flow.graph(write(form, after=late + rest))

    def test_the_entry_block_has_no_phi(self):
        """The function start is no predecessor, so a phi has no value there, also if a loop gives it one later."""
        text = "{}P:\n  v = phi {}\n  c:i1 = eq $x, 0\n  ? c X P\nX:\n  ret {}\n"
        flow.graph(text.format("E:\n  -> P\n", "E:1 P:v", "v"))
        for seen in ("v", "$x"):
            with self.subTest(seen), self.assertRaisesRegex(InvalidProgram, "phi without a value at the function entry"):
                flow.graph(text.format("", "P:v", seen))

    def test_checker_alone(self):
        """A plan that pairs the two writes fails, whoever wrote it."""
        old, new = graphs(MASKED.format(guard=" if $M lanes 3"), MASKED_NEW.format(guard=" lanes 3"))

        def pair(coverage):
            block = dict(oldNodes=[[0, 1]], newNodes=[[0, 1]], map="parallel")
            coverage["contextBlocks"].append(block)
        with self.assertRaisesRegex(RegionError, "writes"):
            bind(old, new, pair)


class IndependentAudit(unittest.TestCase):
    """The audit still answers when the shared correspondence code is blind."""

    def test_shared_omission(self):
        old, new = graphs(MASKED.format(guard=" lanes 3"), MASKED_NEW.format(guard=" if $M lanes 3"))

        def blind(w):
            return {k: w[k] for k in ("location", "bitRange", "laneSet", "otherwise")}
        with mock.patch.object(plan, "write_form", blind), mock.patch.object(matching, "write_form", blind), \
                mock.patch.object(relate, "write_form", blind), mock.patch.object(relate, "require", lambda *_: None):
            with self.assertRaisesRegex(RegionError, "P/0 and P/0 differ"):
                verdict(old, new)

    def test_unknown_field(self):
        """A field that nobody taught the audit about still counts."""
        w = dict(location="$A", bitRange=None, laneSet=None, guard=None, value=dict(imm="7", type="i32"), otherwise="preserve")
        ins = dict(id="P/0", origin=None, opKey="write", flags=[], reads=[], defs=[], writes=[w], effects=None)
        self.assertNotEqual(erased(ins, True), erased(dict(ins, volatile=True), True))
        self.assertNotEqual(erased(ins, True), erased(dict(ins, writes=[dict(w, rounding="up")]), True))


JOIN = """
P:
  c:i1 = eq $x, 0
  ? c {} {}
L:
  a = add $y, 1
  -> J
R:
  b = add $y, 2
  -> J
J:
  v = phi {}
  ret v
"""


class SharedDestinations(unittest.TestCase):
    """P0-2. Two outcomes of one branch can reach the same block."""

    def test_same_block(self):
        text = "P:\n  c:i1 = eq $x, 0\n  ? c J J\nJ:\n  v = phi P:$y\n  ret v\n"
        old, new = graphs(text, text)
        # Both the taken and the untaken edge select the same predecessor.
        self.assertEqual(observe(old, {"$x": 0, "$y": 5}), [5])
        self.assertEqual(observe(old, {"$x": 1, "$y": 5}), [5])
        self.assertEqual(execute(old, {"$x": "poison", "$y": 5}, flow.Semantics)["status"], "undefined")
        done = verdict(old, new)
        self.assertEqual((done.status, done.regions), ("complete", []))
        self.assertEqual(len(done.plan.doc["arcs"]), 2)
        self.assertTrue(verdict(old, flow.graph(text.replace("P:$y", "P:$x"), "new")).bad)

    def test_lost_outcome(self):
        """A graph that lost one outcome of a branch is never complete."""
        text = "P:\n  c:i1 = eq $x, 0\n  ? c J J\nJ:\n  ret $y\n"
        docs = [flow.parse(text, s) for s in ("old", "new")]
        for d in docs:
            del d["edges"][1]
        done = verdict(*map(load, docs))
        self.assertEqual(done.status, "partial")
        self.assertIn("ambiguous-control", done.gaps)

    def test_contradictory_outcomes(self):
        doc = flow.parse("P:\n  c:i1 = eq $x, 0\n  ? c J J\nJ:\n  ret $y\n", "old")
        doc["edges"][1]["condition"]["when"] = True
        self.assertIn("ambiguous-control", verdict(load(doc), load(dict(doc, side="new"))).gaps)


LOOP = """
P:
  n = copy $A
  -> H
H:
  k = phi P:{init} T:{next}
  a = phi P:0 T:a1
  c:i1 = eq k, {limit}
  ? c X T
T:
  a1 = add a, k
  k1 = sub k, 1
  -> H
X:
  ret {out}
"""


def loop(init="n", next="k1", limit="0", out="a"):
    return LOOP.format(init=init, next=next, limit=limit, out=out)


class LoopDependencies(unittest.TestCase):
    """P1-1. A loop depends on each region that its edges or guards use."""

    def duties(self, done):
        return {x["kind"]: x["regions"] for x in done.relations["obligations"]}

    def test_transfer_only(self):
        for change, kinds in ((dict(next="k"), {"backedge"}), (dict(init="$B"), {"init"}),
                              (dict(limit="1"), {"guard", "body"}), (dict(out="k"), {"exit"})):
            with self.subTest(change=change):
                done = verdict(*graphs(loop(), loop(**change)))
                table = self.duties(done)
                self.assertEqual(set(table), {"init", "guard", "body", "backedge", "progress", "exit", "frame"})
                self.assertEqual({x["status"] for x in done.relations["obligations"]}, {"unresolved"})
                found = {k for k, rows in table.items() if rows}
                self.assertLessEqual(kinds - {"body"}, found | {"guard"} if "limit" in change else found)
                self.assertTrue(found)
                touched = {r for rows in table.values() for r in rows}
                self.assertEqual(touched, {r["id"] for r in done.regions})
                for r in done.regions:
                    self.assertEqual(len(r["control"]["loops"]), 1)
                node, = [n for n in done.proof["nodes"] if n["kind"] == "loop"]
                apps = {n["id"] for n in done.proof["nodes"] if n["kind"] == "apply"}
                self.assertEqual(set(node["dependencies"]), apps)

    def test_backedge_owns_nothing(self):
        done = verdict(*graphs(loop(), loop(next="k")))
        r, = done.regions
        self.assertEqual((r["source"]["coveredIds"], r["target"]["coveredIds"]), ([], []))
        self.assertEqual(self.duties(done)["backedge"], [r["id"]])

    def test_guard_only(self):
        text = loop().replace("c:i1 = eq k, 0", "c:i1 = eq k, 0\n  d:i1 = eq a, 0")
        done = verdict(*graphs(text, text.replace("? c X", "? d X")))
        r, = done.regions
        self.assertEqual(self.duties(done)["guard"], [r["id"]])

    def test_slots(self):
        text = "P:\n  $K := $A\n  -> H\nH:\n  c:i1 = eq $K, 0\n  ? c X T\nT:\n  j = sub $K, 1\n  $K := {}\n  -> H\nX:\n  ret $K\n"
        done = verdict(*graphs(text.format("j"), text.format("$B")))
        self.assertTrue(self.duties(done)["backedge"])

    def test_outside_regions_stay_out(self):
        text = loop().replace("  ret a", "  z = add a, 1\n  ret z")
        done = verdict(*graphs(text.replace("z = add a, 1", "y = add a, 1\n  z = add y, 0"), text))
        self.assertEqual({k for k, rows in self.duties(done).items() if rows}, set())


class Demand(unittest.TestCase):
    """P1-3. Names of intermediate values do not change what a read needs."""

    def entries(self, text, location="$V", lanes=15):
        rows, gaps = demand(flow.graph(text), location, lanes=lanes)
        return {tuple(need) for kind, *need in rows if kind == "entry"}, gaps

    def test_reported_case(self):
        a = self.entries("P:\n  $V := $X if $M\n  ret $V\n")
        b = self.entries("P:\n  v = copy $X\n  m = copy $M\n  $V := v if m\n  ret $V\n")
        self.assertEqual({n for n, *_ in a[0]}, {"$V", "$X", "$M"})
        self.assertEqual(a, b)

    def test_forms(self):
        forms = dict(
            computed_mask=("P:\n  m = and $M, 3\n  $V := 7 if m\n  ret $V\n",
                           "P:\n  $T := $M\n  m = and $T, 3\n  $G := m\n  $V := 7 if $G\n  ret $V\n"),
            partial=("P:\n  $V[0:16] := $X\n  ret $V\n", "P:\n  x:i16 = copy $X\n  $V[0:16] := x\n  ret $V\n"),
            lanes=("P:\n  $V := $X lanes 3\n  ret $V\n", "P:\n  x = copy $X\n  $V := x lanes 3\n  ret $V\n"),
            joined=("P:\n  c:i1 = eq $n, 0\n  ? c L R\nL:\n  $V := $X\n  -> J\nR:\n  $V := $Y\n  -> J\nJ:\n  ret $V\n",
                    "P:\n  x = copy $X\n  y = copy $Y\n  c:i1 = eq $n, 0\n  ? c L R\nL:\n  -> J\nR:\n  -> J\nJ:\n"
                    "  v = phi L:x R:y\n  $V := v\n  ret $V\n"),
            loop=("P:\n  $V := $X\n  -> H\nH:\n  c:i1 = eq $V, 0\n  ? c E T\nT:\n  w = sub $V, $S\n  $V := w\n  -> H\nE:\n  ret $V\n",
                  "P:\n  x = copy $X\n  -> H\nH:\n  v = phi P:x T:w\n  c:i1 = eq v, 0\n  ? c E T\nT:\n  w = sub v, $S\n  -> H\n"
                  "E:\n  $V := v\n  ret $V\n"))
        for name, pair in forms.items():
            with self.subTest(name=name):
                a, b = (self.entries(t)[0] for t in pair)
                self.assertTrue(a)
                self.assertEqual(a, b)

    def test_agrees_with_liveness(self):
        import cases
        for path, doc in cases.documents():
            if "expected" in path:
                continue
            g = load(doc)
            need = {n for x in g.exits for o in x["observes"] if "loc" in o["read"]
                    for k, n, *_ in demand(g, o["read"]["loc"], lanes=15)[0] if k == "entry"}
            live = {g.value[v][1] for v in g.live()[g.entry] if g.value[v][0] == "entry"}
            with self.subTest(path=path):
                if all("loc" in o["read"] for x in g.exits for o in x["observes"]) and len(g.exits) == 1:
                    self.assertLessEqual(need, live)

    def test_every_lane(self):
        """The checker looks at each lane that some write names."""
        graph = flow.graph("P:\n  $V := $X lanes 2\n  ret $V\n")
        self.assertEqual(observed_entries(graph), {"$V", "$X"})

    def test_shared_dag(self):
        """A chain of doublings has 2**200 paths and 200 values."""
        body = "".join(f"  a{k + 1} = add a{k}, a{k}\n" for k in range(200))
        self.assertEqual({n for n, *_ in self.entries(f"P:\n  a0 = copy $X\n{body}  $V := a200\n  ret $V\n")[0]}, {"$X"})

    def test_unknown_source(self):
        _, gaps = self.entries("P:\n  %unknown-effect $X\n  x = copy $X\n  $V := x\n  ret $V\n")
        self.assertEqual(gaps, [("P/0", "unknown-effect")])


class Transport(unittest.TestCase):
    def test_context_is_compressed_evidence(self):
        old, new = graphs(MASKED.format(guard=""), MASKED_NEW.format(guard=""))
        _, _, plans = setup(old, new)
        self.assertTrue(pairs_of(plans[0].context, old, new))


if __name__ == "__main__":
    unittest.main()
