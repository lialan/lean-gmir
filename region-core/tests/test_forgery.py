"""Plans that a search would not write. The checker must still refuse them."""
import copy
import unittest

from support import Graph, Syntax, close, evidence, flow, contract, guards
from region_core.alignment.plan import finish
from region_core.binding import check_binding, check_function, relate
from region_core.canon import RegionError, digest, loads, local_id


def graphs(*sources):
    """Build both graphs from text or from edited documents."""
    made = [flow.parse(x, s) if isinstance(x, str) else x for x, s in zip(sources, ("old", "new"))]
    return [Graph(x) if isinstance(x, dict) else x for x in made]


def cut(old, new, a, b, role="join"):
    c = dict(kind="control", role=role, ports=[])
    for g, name, at in ((old, "oldPoint", a), (new, "newPoint", b)):
        c[name] = g.point(g.block_index[at], g.head(g.block_index[at]))
    c["id"] = local_id(c)
    return c


def forge(texts, blocks, routes, pairs, edit=lambda plan, done: None):
    """Build all evidence of a hand-written plan, then run the checker.

    `routes` lists (from, to, old edges, new edges). `pairs` lists instruction
    ids. Return the coverage status and the open gaps.
    """
    old, new = graphs(*texts)
    made = contract.build(old, new, [dict(side="old"), dict(side="new")], "abstract")
    cuts = {a: cut(old, new, a, b, "entry" if k == 0 else "join") for k, (a, b) in enumerate(blocks)}
    arcs = []
    for a, b, left, right in routes:
        arc = {"from": cuts[a]["id"], "to": cuts[b]["id"], "oldRoute": dict(edges=left, steps=[len(left)]),
               "newRoute": dict(edges=right, steps=[len(right)]), "guardRefs": guards(old, new, left, right), "eventRefs": dict(old=[], new=[])}
        arcs.append(dict(arc, id=local_id(arc)))
    nodes = [(old.index[a], new.index[b]) for a, b in pairs]
    doc, context = finish(old, new, digest(made), nodes, list(cuts.values()), arcs, [],
                          dict(alternatives=[], truncated=False, parent=None, expansions=[]))
    plan = type("Plan", (), dict(doc=doc, context=context))
    done = close(plan, old, new, made, evidence.budget()["limits"])
    edit(doc, done)
    gaps = check_function(old, new, made, doc, done.coverage, done.regions)
    relation = relate(old, new, doc, done.coverage)
    for r in done.regions:
        row = dict(inputs=r["entry"]["inputs"], outputs=r["exits"][0]["outputs"], frame=r["frame"],
                   dag=done.statements[r["id"]]["dag"])
        check_binding(old, new, made, relation, r, row, Syntax)
    return done.coverage["status"], gaps


BRANCH = "P:\n  c:i1 = eq $x, 0\n  ? c L R\n"
JOIN = BRANCH + "L:\n  -> J\nR:\n  -> J\nJ:\n  v = phi L:{} R:{}\n  -> X\nX:\n  ret v\n"
ENTRY = [("P/0", "P/0")]


class Forged(unittest.TestCase):
    def refused(self, *args, **kw):
        try:
            status, gaps = forge(*args, **kw)
        except RegionError:
            return
        self.assertEqual(status, "partial")
        self.assertTrue(gaps)

    def test_honest_plans(self):
        same = [(x, x) for x in ("J", "X")]
        steps = [("P", "J", ["P@0", "L@0"], ["P@0", "L@0"]), ("P", "J", ["P@1", "R@0"], ["P@1", "R@0"]),
                 ("J", "X", ["J@0"], ["J@0"])]
        text = JOIN.format("$y", "$z")
        self.assertEqual(forge((text, text), [("P", "P"), *same], steps, [*ENTRY, ("J/0", "J/0")]), ("complete", []))

    def test_phi_inside_a_route(self):
        steps = [("P", "X", ["P@0", "L@0", "J@0"], ["P@0", "L@0", "J@0"]),
                 ("P", "X", ["P@1", "R@0", "J@0"], ["P@1", "R@0", "J@0"])]
        self.refused((JOIN.format("$y", "$z"), JOIN.format("$z", "$y")), [("P", "P"), ("X", "X")], steps,
                     [*ENTRY, ("J/0", "J/0")])

    def test_crossed_exits(self):
        text = BRANCH + "L:\n  -> M\nR:\n  -> N\nM:\n  ret $y\nN:\n  ret $z\n"
        other = text.replace("-> M", "-> Q").replace("-> N", "-> M").replace("-> Q", "-> N")
        self.refused((text, other), [(x, x) for x in "PLRMN"],
                     [("P", "L", ["P@0"], ["P@0"]), ("P", "R", ["P@1"], ["P@1"])], ENTRY)

    def test_inverted_guard(self):
        text = BRANCH + "L:\n  ret $y\nR:\n  ret $z\n"
        other = text.replace("? c L R", "? c R L")

        def run(edit=lambda plan, done: None):
            return forge((text, other), [(x, x) for x in "PLR"],
                         [("P", "L", ["P@0"], ["P@1"]), ("P", "R", ["P@1"], ["P@0"])], ENTRY, edit)
        seen = []
        self.assertEqual(run(lambda plan, done: seen.extend(done.statements.values())), ("complete", []))
        # The statement asks for the complement of the old condition.
        self.assertEqual([sum(n[0] == "not" for n in x["dag"]["nodes"]) for x in seen], [1])

        def relabel(plan, done):
            for c in plan["cuts"]:
                for p in c["ports"]:
                    p["view"] = "same"
        with self.assertRaisesRegex(RegionError, "cuts.*ports"):
            run(relabel)

        def omit(plan, done):
            for x in done.statements.values():
                x["dag"] = dict(x["dag"], nodes=[n for n in x["dag"]["nodes"] if n[0] != "not"])
        with self.assertRaisesRegex(RegionError, "instances.*dag"):
            run(omit)

    def test_unrelated_definitions(self):
        """Pairs (p,p), (q,p) and (q,q) do not relate the old p to the new q."""
        head = "P:\n  a = add $x, 1\n  b = add $x, 2\n  p = xor a, $y\n  q = xor b, $y\n"
        texts = head + "  r = sub p, 1\n  ret r, q\n", head + "  r = add q, 0xffffffff\n  ret r, q\n"
        pairs = [("P/0", "P/0"), ("P/1", "P/1"), ("P/2", "P/2"), ("P/3", "P/2"), ("P/3", "P/3")]
        with self.assertRaisesRegex(RegionError, "entry.inputs.* source"):
            forge(texts, [("P", "P")], [], pairs)

    def test_places_of_results(self):
        texts = [f"P:\n  $A := {a}\n  $B := {b}\n  ret {r}\n" for a, b, r in (
            ("$x", "$y", "$A, $B"), ("$y", "$x", "$B, $A"))]
        with self.assertRaisesRegex(RegionError, "different places"):
            forge(texts, [("P", "P")], [], [("P/0", "P/0"), ("P/1", "P/1")])

    def test_moved_trap(self):
        """A division may not move above the branch that guards it."""
        shape = "P:\n{}  c:i1 = eq $y, 0\n  ? c L R\nL:\n  -> J\nR:\n{}  -> J\nJ:\n  v = phi L:0 R:d\n  ret v\n"
        texts = shape.format("", "  d = udiv $x, $y\n"), shape.format("  d = udiv $x, $y\n", "")
        docs = [flow.parse(t, s) for t, s in zip(texts, ("old", "new"))]
        docs = [copy.deepcopy(d if isinstance(d, dict) else d.doc) for d in docs]
        for d in docs:
            for ins in d["instrs"]:
                if ins["opKey"] == "udiv":
                    ins["effects"] = dict(mayRead=[], mustWrite=[], mayWrite=[], guardedWrites=[], unknowns=[],
                                          events=[], mayTrap=True)
        steps = [("P", "L", ["P@0"], ["P@0"]), ("P", "R", ["P@1"], ["P@1"]), ("L", "J", ["L@0"], ["L@0"]),
                 ("R", "J", ["R@0"], ["R@0"])]
        status, gaps = forge(docs, [(x, x) for x in "PLRJ"], steps,
                             [("P/0", "P/1"), ("R/0", "P/0"), ("J/0", "J/0")])
        self.assertEqual((status, gaps), ("partial", ["may-trap"]))

    def trapping(self, *texts):
        docs = [copy.deepcopy(flow.parse(t, s)) for t, s in zip(texts, ("old", "new"))]
        for d in docs:
            for ins in d["instrs"]:
                if ins["opKey"] == "udiv":
                    ins["effects"] = dict(mayRead=[], mustWrite=[], mayWrite=[], guardedWrites=[], unknowns=[],
                                          events=[], mayTrap=True)
        return docs

    def test_trap_on_a_new_path(self):
        """The new program divides on both paths, the old one only on L."""
        old = BRANCH + "L:\n  d = udiv $x, $y\n  -> J\nR:\n  -> J\nJ:\n  ret $x\n"
        new = old.replace("R:\n  -> J", "R:\n  -> L")
        pairs = [*ENTRY, ("L/0", "L/0")]
        exclude = [("P", "J", ["P@0", "L@0"], ["P@0", "L@0"]), ("P", "J", ["P@1", "R@0"], ["P@1", "R@0", "L@0"])]
        # One new block stands for two old blocks, or a route runs through it.
        twice = [("P", "L", ["P@0"], ["P@0"]), ("P", "R", ["P@1"], ["P@1", "R@0"]),
                 ("L", "J", ["L@0"], ["L@0"]), ("R", "J", ["R@0"], ["L@0"])]
        through = [("P", "L", ["P@0"], ["P@0"]), ("L", "J", ["L@0"], ["L@0"]),
                   ("P", "J", ["P@1", "R@0"], ["P@1", "R@0", "L@0"])]
        for blocks, steps in (([("P", "P"), ("L", "L"), ("R", "L"), ("J", "J")], twice),
                              ([("P", "P"), ("L", "L"), ("J", "J")], through), ([("P", "P"), ("J", "J")], exclude)):
            with self.subTest(blocks=blocks):
                status, gaps = forge(self.trapping(old, new), blocks, steps, pairs)
                self.assertEqual(status, "partial")
                self.assertIn("may-trap", gaps)
        same = self.trapping(old, old)
        self.assertEqual(forge(same, [(x, x) for x in "PLRJ"], [
            ("P", "L", ["P@0"], ["P@0"]), ("P", "R", ["P@1"], ["P@1"]), ("L", "J", ["L@0"], ["L@0"]),
            ("R", "J", ["R@0"], ["R@0"])], pairs), ("complete", []))

    def test_malformed_shapes(self):
        """Wrong shapes that the schema allows end in a rejection."""
        text = "P:\n  a = add $x, 1\n  ret a\n"
        for nodes in ([[1]], [[0, 1, 2]], [[]]):
            def damage(plan, done, nodes=nodes):
                done.coverage["contextBlocks"][0]["oldNodes"] = nodes
            with self.assertRaises(RegionError):
                forge((text, text), [("P", "P")], [], ENTRY, damage)
        with self.assertRaises(RegionError):
            loads("[" * 200000 + "]" * 200000)


if __name__ == "__main__":
    unittest.main()
