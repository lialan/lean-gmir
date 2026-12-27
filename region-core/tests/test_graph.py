"""Dominators, loops, value identity and large inputs."""
import copy
import time
import unittest

from support import closed, flow, load, setup, stored
from region_core.graph import cfg, gate
from region_core.keys import locate_changes
from region_core.canon import RegionError


def reach(entry, succ, without=None):
    seen, todo = set(), [entry] if entry != without else []
    while todo:
        b = todo.pop()
        if b not in seen:
            seen.add(b)
            todo += [t for t in succ[b] if t != without]
    return seen


class Analysis(unittest.TestCase):
    def test_dominance_and_back_edges(self):
        # E20. Removing a dominator makes its descendants unreachable.
        def check(succ, headers, multiple_entries=False):
            n = len(succ)
            seen = reach(0, succ)
            idom = cfg.dominators(0, succ)
            self.assertEqual(set(idom), seen)
            for d in seen:
                left = reach(0, succ, d)
                for b in seen:
                    self.assertEqual(cfg.dominates(idom, d, b), b not in left, (succ, d, b))
            found, irreducible = cfg.loops(0, succ, idom)
            back = {(u, v) for u in seen for v in succ[u] if cfg.dominates(idom, v, u)}
            self.assertEqual({x["header"] for x in found}, {v for _, v in back})
            self.assertEqual({(u, x["header"]) for x in found for u in x["latches"]}, back)
            # Without its back edges a reducible graph has no cycle.
            rest = [[v for v in succ[u] if (u, v) not in back] for u in range(n)]
            cyclic = any(u in reach(v, rest) for u in seen for v in rest[u])
            self.assertEqual(bool(irreducible), cyclic, succ)
            self.assertEqual({v for _, v in back}, headers)
            self.assertEqual(cyclic, multiple_entries)

        check([[1, 2], [3], [3], [], [4]], set())  # Diamond with unreachable self-loop.
        check([[0]], {0})
        check([[1], [2, 3], [1], [1]], {1})  # Two latches.
        check([[1], [2, 4], [2, 3], [1], []], {1, 2})  # Nested loops.
        check([[1, 2], [2], [1]], set(), multiple_entries=True)

    def test_long_chain(self):
        # E32: no recursion and no limit on the size of the context.
        count = 100000
        lines = "".join(f"  v{k} = add v{k-1}, $y\n" for k in range(1, count))
        start = time.monotonic()
        tail = "\n  ret r\n"
        old = flow.graph(f"P:\n  v0 = copy $x\n{lines}  a = and v{count-1}, 255\n  r = and a, 15{tail}")
        new = flow.graph(f"P:\n  v0 = copy $x\n{lines}  r = and v{count-1}, 15{tail}", "new")
        plan, done = closed(old, new)
        self.assertEqual([(r["source"]["coveredIds"], r["target"]["coveredIds"]) for r in done.regions],
                         [([[count, count + 2]], [[count, count + 1]])])
        self.assertLessEqual(plan.stats["visitedNodes"], 4 * (len(old.instrs) + len(new.instrs)))
        self.assertLess(time.monotonic() - start, 120)

    def test_shared_ladder(self):
        # A tree of this ladder has 2^64 nodes.
        steps = "".join(f"  v{k} = add v{k-1}, v{k-1}\n" for k in range(1, 65))
        old, new = (flow.graph(f"P:\n  v0 = add $x, {c}\n{steps}  ret v64\n", s) for c, s in ((0, "old"), (1, "new")))
        _, done = closed(old, new)
        self.assertEqual(len(done.regions), 1)
        rid = done.regions[0]["id"]
        self.assertEqual(len(done.statements[rid]["dag"]["nodes"]), 2 * 65)
        self.assertEqual(done.failures[rid][1], "verifier-limit")

    def test_walk_checks_the_source_after_each_edge(self):
        graph = flow.graph("P:\n  -> L\nL:\n  -> J\nJ:\n  ret $x\n")
        first, second = (e["id"] for e in graph.edges)
        self.assertEqual(gate.walk(graph, "route", dict(edges=[first, second]), 0, 2), (0, 1))
        for path in ([first, first], [second], ["missing"]):
            with self.assertRaisesRegex(RegionError, "not connected"):
                gate.walk(graph, "route", dict(edges=path), 0, 2)

    def test_definition_order(self):
        bad = flow.parse("P:\n  a = add $x, 1\n  b = add a, 1\n  ret b\n", "old")
        ids = bad["blocks"][0]["instrs"]
        bad["instrs"][0]["reads"][0] = {"def": ids[1] + "#0", "type": "i32"}
        with self.assertRaisesRegex(RegionError, "after its use"):
            load(bad)
        with self.assertRaises(RegionError):
            flow.graph("P:\n  c:i1 = eq $x, 0\n  ? c L J\nL:\n  a = add $x, 1\n  -> J\nJ:\n  ret a\n")


class Keys(unittest.TestCase):
    """E31: one changed field makes exactly that operation unmatched."""
    BASE = "P:\n  a = add $x, $y\n  b = sub a, 7\n  r = xor b, $y\n  ret r\n"

    def changed(self, edit):
        old = flow.parse(self.BASE, "old")
        new = copy.deepcopy(dict(old, side="new"))
        edit(new["instrs"][1])
        pair = load(old), load(new)
        made, _, plans = setup(*pair)
        locate_changes(*pair, "0" * 64, dict(status="ignored", old=0, new=0))
        context = {i for b in plans[0].context for lo, hi in b["newNodes"] for i in range(lo, hi)}
        return 1 not in context

    def test_each_field(self):
        self.assertFalse(self.changed(lambda ins: None))
        for edit in (lambda i: i.update(opKey="add"), lambda i: i.update(flags=["nuw"]),
                     lambda i: i["reads"][1].update(imm="00000008"), lambda i: i["reads"].reverse()):
            self.assertTrue(self.changed(edit))

    def test_unique_values(self):
        """Two choices are never one value, even with equal text."""
        def choice(text, side):
            doc = flow.parse(text, side)
            for ins in doc["instrs"]:
                if ins["opKey"] == "choice":
                    ins["valueIdentity"] = "unique"
            return load(doc)
        text = "P:\n  a = choice $x\n  b = choice $x\n  r = sub a, b\n  ret r\n"
        for other in (text.replace("sub a, b", "sub a, a"), text.replace("sub a, b", "sub b, a")):
            plan, done = closed(choice(text, "old"), choice(other, "new"))
            self.assertTrue(done.regions)
            self.assertTrue(all(r["id"] in done.failures or done.statements[r["id"]]["dag"]["outputs"]
                                for r in done.regions))
        _, done = closed(choice(text, "old"), choice(text, "new"))
        self.assertEqual(done.regions, [])


class Loops(unittest.TestCase):
    def test_real_loop(self):
        for g in stored("SA01/count_mask"):
            loop, = g.loops
            self.assertEqual([g.blocks[loop["header"]], [g.blocks[b] for b in loop["latches"]]], ["bb.1", ["bb.2"]])
            self.assertEqual(g.irreducible, [])


if __name__ == "__main__":
    unittest.main()
