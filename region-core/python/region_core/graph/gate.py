"""Decide whether an alignment plan means anything. Every plan passes here.

Generated plans, plans written by hand and strict replay share this gate. It
reads the two graphs and the document. It uses none of the code that searches
for a plan or that recovers ports from one, and it accepts no digest as a
reason. A rejected plan is malformed. A plan with a named gap is incomplete
and can still pass.
"""
from dataclasses import dataclass, field

from .. import schema
from ..canon import local_id, require

SYNC = "sync"


@dataclass
class Product:
    """Pairs of blocks that run together, and the steps between them."""
    forward: dict = field(default_factory=dict)
    rows: list = field(default_factory=list)
    tails: dict = field(default_factory=dict)
    stalls: list = field(default_factory=list)
    still: list = field(default_factory=list)
    named: tuple = ()

    def pair(self, a, b):
        require(self.forward.setdefault(a, b) == b, "cuts[] pair one block with two blocks")


@dataclass
class Row:
    """One step. Each route is a tuple of edge indices."""
    start: tuple
    left: tuple
    right: tuple
    end: tuple
    phased: bool
    guard: tuple = None


def head(g, b):
    """Number of phis. The graph model lets them stand only at the start."""
    start, end = g.ranges[b]
    k = start
    while k < end and g.instrs[k]["opKey"] == "phi":
        k += 1
    return k - start


def position(g, side, point, name):
    """Return the block of a point. Phase 1 knows one point per block."""
    require(type(point) is list and len(point) == 3, name + " shape")
    where, block, k = point
    require(where == side, name + " names the wrong graph")
    require(type(block) is str and block in g.block_index, name + " block")
    b = g.block_index[block]
    require(type(k) is int and 0 <= k <= g.ranges[b][1] - g.ranges[b][0], name + " index")
    require(k >= head(g, b), name + " splits a phi group")
    return b, k


def before(g, b, k, name):
    """The definition `name` is complete at offset k of block b."""
    require(name in g.lookup, "cuts[].ports[] definition")
    v = g.lookup[name]
    kind, a, _ = g.value[v]
    if kind not in ("instr", "merge", "write") or v in g.const:
        return True
    home = a if kind == "merge" else g.home[a]
    if home == b:
        return kind == "merge" or a < g.ranges[b][0] + k
    while b != home and g.idom.get(b, b) != b:
        b = g.idom[b]
    return b == home


def check_cuts(doc, graphs):
    control, seen, entry = {}, set(), []
    for c in doc["cuts"]:
        require(c["id"] not in control and c["id"] not in seen, "cuts[].id")
        seen.add(c["id"])
        keys = ("oldPoint", "newPoint", "phase", "role") if c["kind"] == "control" else ("anchorOld", "anchorNew")
        need = {"id", "kind", "ports", *keys}
        require(need - {"phase"} <= set(c) <= need, "cuts[] fields of a " + c["kind"] + " cut")
        if c["kind"] == "dataflow":
            for g, side, at, read in zip(graphs, ("old", "new"), keys, ("oldRead", "newRead")):
                b, k = position(g, side, c[at], "cuts[]." + at)
                require(all(before(g, b, k, p[read]["def"]) for p in c["ports"]), f"cuts[].{at} before a listed definition")
            continue
        require(not c["ports"], "cuts[].ports of a control cut")
        points = []
        for g, side, at in zip(graphs, ("old", "new"), keys):
            b, k = position(g, side, c[at], "cuts[]." + at)
            # A route lists edges only, so no step can stop inside a block.
            require(k == head(g, b), f"cuts[].{at} is not the block entry")
            points.append(b)
        phase = c.get("phase", SYNC)
        key = (*points, phase)
        require(key not in seen, "cuts[] repeat one cutpoint")
        seen.add(key)
        control[c["id"]] = (tuple(points), phase)
        if c["role"] == "entry":
            entry.append(key)
    require(entry == [(graphs[0].entry, graphs[1].entry, SYNC)], "cuts[] entry")
    return control


def walk(g, name, route, start, end):
    """Follow one route edge by edge. Return edge indices."""
    here, table, result = start, {g.edges[e]["id"]: e for e in g.out[start]}, []
    arrivals = 0
    for x in route["edges"]:
        require(x in table, f"{name} is not connected at {x}")
        e = table[x]
        here = g.target(e)
        require(here is not None, f"{name} has no target at {x}")
        arrivals += here == end
        result.append(e)
        table = {g.edges[f]["id"]: f for f in g.out[here]}
    require(here == end, f"{name} misses its end")
    if result:
        require(arrivals == route.get("stopHit", 1), f"{name}.stopHit")
    else:
        require("stopHit" not in route, f"{name}.stopHit of a stationary side")
    return tuple(result)


def branch(g, part):
    """The conditional edges of one step, as (edge, value, outcome)."""
    return [(e, *g.conditions[e]) for e in part if g.edges[e]["condition"] is not None]


def events_of(g, route):
    return [g.instrs[i]["id"] for e in route for i in range(*g.ranges[g.source(e)])
            if (g.instrs[i]["effects"] or {}).get("events")]


def check_arc(arc, graphs, control, product, gaps):
    """Check one arc and add its steps. Return its list of steps."""
    old, new = graphs
    (start, first), (end, last) = control[arc["from"]], control[arc["to"]]
    routes = arc["routes"]
    counts = [arc[k]["steps"] for k in ("oldRoute", "newRoute")]
    require(counts[0] and len(counts[0]) == len(counts[1]), "arcs[] steps")
    for route, steps, name in zip(routes, counts, ("oldRoute", "newRoute")):
        require(all(n >= 0 for n in steps) and sum(steps) == len(route), f"arcs[].{name}.steps")
    phased = first != SYNC or last != SYNC or 0 in counts[0] or 0 in counts[1]
    here, at, rows, refs = start, [0, 0], [], []
    for pair in zip(*counts):
        require(any(pair), "arcs[] has an empty step on both sides")
        parts = [route[at[s]:at[s] + n] for s, (route, n) in enumerate(zip(routes, pair))]
        at = [at[s] + n for s, n in enumerate(pair)]
        there = tuple(g.target(p[-1]) if p else b for g, p, b in zip(graphs, parts, here))
        row = Row(here, *parts, there, phased)
        if not phased:
            x, y = (branch(g, p) for g, p in zip(graphs, parts))
            require(len(x) == len(y) <= 1, "guardRefs need one branch per step")
            if x:
                (e, _, a), (f, _, b) = x[0], y[0]
                ref = dict(old=old.edges[e]["id"], new=new.edges[f]["id"], view="same" if a == b else "not")
                refs.append(ref)
                row.guard = e, f, ref["view"]
            product.pair(*there)
        rows.append(row)
        here = there
    require(here == end, "arcs[] steps miss the end")
    # Guards of a phased arc are not one instant. Its phaseSteps list them.
    require(arc["guardRefs"] == refs, "arcs[].guardRefs")
    require(arc["eventRefs"] == {s: events_of(g, r) for g, r, s in zip(graphs, routes, ("old", "new"))}, "arcs[].eventRefs")
    if phased:
        gap = dict(name="phase-relation", blocks="composition", old=arc["from"], new=arc["to"])
        require(gap in gaps, "gaps[] phase relation of an arc")
    product.rows += rows
    return rows


def stalled(moves, side):
    """Find a cycle in which the given side, or each side, never moves."""
    graph = {a: [b for b, still in rows if (all(still) if side is None else still[side])]
             for a, rows in moves.items()}
    state = {}
    for root in graph:
        if state.get(root):
            continue
        stack = [(root, iter(graph[root]))]
        state[root] = 1
        while stack:
            node, rows = stack[-1]
            for t in rows:
                if state.get(t) == 1:
                    return True
                if t not in state:
                    state[t] = 1
                    stack.append((t, iter(graph.get(t, ()))))
                    break
            else:
                state[node] = 2
                stack.pop()
    return False


def tail(g, b, aligned):
    """Blocks from b to an exit along single edges, or None."""
    chain = [b]
    while len(g.out[b]) == 1 and g.conditions[g.out[b][0]] is None:
        b = g.target(g.out[b][0])
        if b is None or b in aligned or b in chain:
            return None
        chain.append(b)
    return None if g.out[b] else chain


def side_coverage(g, s, leaving, control, product):
    """Every edge that can leave an aligned block lies on some arc.

    A cut whose arcs run in lockstep covers its edges alone. Where one side
    waits, its outcomes can appear at another phase of the same block, so all
    cuts of that block share the list. A cut inside a phase, or the inside of
    a phased route, can forbid an outcome, such as an exit halfway through two
    iterations. The open phase relation that `check_arc` demands covers that.
    """
    missing, used = set(), set()
    aligned = {p[s] for p, phase in control.values()} | {r.end[s] for r in product.rows} | {
        r.start[s] for r in product.rows}
    shared = {}
    for cut, arcs in leaving.items():
        shared.setdefault(control[cut][0][s], []).extend(arcs)
    for cut, arcs in leaving.items():
        pair, phase = control[cut]
        if any(r.phased for arc in arcs for r in arc):
            arcs = shared[pair[s]]
        routes = [([e for r in arc for e in (r.right if s else r.left)], any(r.phased for r in arc)) for arc in arcs]
        if not routes:
            chain = tail(g, pair[s], aligned)
            if chain is None:
                missing.add(g.blocks[pair[s]])
            else:
                product.tails.setdefault(pair, [None, None])[s] = chain
                used.update(chain)
            continue
        trie, lockstep = {}, set()
        for route, phased in routes:
            node = trie
            for e in route:
                if not phased:
                    lockstep.add(id(node))
                node = node.setdefault(e, {})
        todo = [(pair[s], trie)] if trie else []
        while todo:
            b, node = todo.pop()
            used.add(b)
            if phase == SYNC and (node is trie or id(node) in lockstep) and set(g.out[b]) != set(node):
                missing.add(g.blocks[b])
            for e, rest in node.items():
                used.add(g.target(e))
                if rest:
                    todo.append((g.target(e), rest))
    missing |= {g.blocks[b] for b in g.order if b not in used}
    return missing


def joint_coverage(graphs, arcs, row, named):
    """Each pair of outcomes has an arc or a listed, justified exclusion."""
    listed = {}
    for x in row["excludedPairs"]:
        key = tuple(x["oldPrefix"]), tuple(x["newPrefix"])
        require(key not in listed, "pairCoverage[].excludedPairs repeat a pair")
        listed[key] = x["obligationId"]
    if any(r.phased for arc in arcs for r in arc):
        # The phase relation covers these pairs. It stays an open gap.
        require(not listed, "pairCoverage[].excludedPairs of a phased cut")
        return
    todo = [([], [], arcs)]
    while todo:
        left, right, group = todo.pop()
        depth, table = len(left), {}
        for arc in group:
            if len(arc) > depth:
                table.setdefault((arc[depth].left, arc[depth].right), []).append(arc)
        for (p, q), rest in table.items():
            todo.append((left + [p], right + [q], rest))
        firsts, seconds = dict.fromkeys(p for p, _ in table), dict.fromkeys(q for _, q in table)
        for p in firsts:
            for q in seconds:
                if (p, q) in table:
                    continue
                names = [[g.edges[e]["id"] for part in (*done, last) for e in part]
                         for g, done, last in zip(graphs, (left, right), (p, q))]
                why = listed.pop((tuple(names[0]), tuple(names[1])), None)
                if any(g.blocks[g.source(e)] in named[s] for s, (g, part) in enumerate(zip(graphs, (p, q))) for e in part):
                    continue
                require(why is not None, "pairCoverage[] misses a pair of outcomes")
                # The matching guard of p takes the other outcome of q.
                other = [x for x in table if x[0] == p]
                ids = set()
                for x in other:
                    guard = table[x][0][depth].guard
                    mine, = branch(graphs[1], q) or [None]
                    if guard and mine and graphs[1].conditions[guard[1]] == (mine[1], not mine[2]):
                        ids.add(local_id(dict(old=graphs[0].edges[guard[0]]["id"], new=graphs[1].edges[guard[1]]["id"],
                                              view=guard[2])))
                require(why in ids, "pairCoverage[].excludedPairs[].obligationId")
    require(not listed, "pairCoverage[].excludedPairs name no pair of outcomes")


def structure(doc, old, new):
    """Check cuts, routes, guards and events. Return them with the product."""
    schema.check(doc, "AlignmentPlan/v1")
    graphs = old, new
    require(doc["graphs"] == dict(old=old.digest, new=new.digest), "graphs")
    control = check_cuts(doc, graphs)
    product = Product(named=tuple({x[s] for x in doc["gaps"] if x[s] and x["blocks"] == "coverage"} for s in ("old", "new")))
    arcs, moves, names = [], {}, set()
    for arc in doc["arcs"]:
        require(arc["id"] not in names, "arcs[].id")
        names.add(arc["id"])
        require(arc["from"] in control and arc["to"] in control, "arcs[] cut reference")
        (start, _), (end, _) = control[arc["from"]], control[arc["to"]]
        routes = []
        for s, (g, name) in enumerate(zip(graphs, ("oldRoute", "newRoute"))):
            require(arc[name]["edges"] or start[s] == end[s], f"{name} stationary point changed")
            routes.append(walk(g, name, arc[name], start[s], end[s]))
        arcs.append(dict(arc, routes=routes))
        moves.setdefault(arc["from"], []).append((arc["to"], [not r for r in routes]))
    require(not stalled(moves, None), "arcs[] form a cycle where both sides stand still")
    for pair, phase in control.values():
        if phase == SYNC:
            product.pair(*pair)
    leaving = {c: [] for c in control}
    for arc in arcs:
        leaving[arc["from"]].append(check_arc(arc, graphs, control, product, doc["gaps"]))
    return control, product, arcs, moves, leaving


def uncovered(doc, old, new):
    """Blocks of each side whose outcomes the plan leaves open.

    The author of a plan uses this to name them. The gate accepts no other.
    """
    control, product, _, _, leaving = structure(doc, old, new)
    return [sorted(side_coverage(g, s, leaving, control, product)) for s, g in enumerate((old, new))]


def check_plan(doc, old, new):
    """Return the checked product of both control graphs, or raise.

    This is the gate for closure, binding and replay.
    """
    product = inspect_plan(doc, old, new)
    require(not product.still, f"arcs[] coverage of blocks {product.still} on a side that stands still")
    return product


def inspect_plan(doc, old, new):
    """Like `check_plan`, but list the open blocks of a side that stands still.

    Such a plan says that one side waits through a whole cycle. It is well
    formed, yet no region and no proof may start from it.
    """
    graphs = old, new
    control, product, arcs, moves, leaving = structure(doc, old, new)
    require((doc["coverage"] == "complete") == (not doc["gaps"]), "alignment.coverage")
    entered = {arc["to"] for arc in arcs}
    for c, (_, phase) in control.items():
        require(phase == SYNC or leaving[c] and c in entered, "cuts[].phase without a way in and out")
    if not doc["gaps"]:
        seen, todo = set(), [c["id"] for c in doc["cuts"] if c.get("role") == "entry"]
        while todo:
            c = todo.pop()
            if c not in seen:
                seen.add(c)
                todo.extend(t for t, _ in moves.get(c, ()))
        require(seen == set(control), "cuts[] without a path from entry")
    product.stalls = [s for s in (0, 1) if stalled(moves, s)]
    for s, g in enumerate(graphs):
        missing = side_coverage(g, s, leaving, control, product) - product.named[s]
        if s in product.stalls:
            product.still += sorted(missing)
            continue
        require(not missing, f"arcs[] coverage of {g.side} blocks {sorted(missing)}")
    for pair, sides in product.tails.items():
        require(None not in sides or any(g.blocks[b] in product.named[s] for s, (g, b) in enumerate(zip(graphs, pair))),
                "arcs[] coverage of an exit")
    rows = {x["cut"]: x for x in doc["pairCoverage"]}
    require(len(rows) == len(doc["pairCoverage"]) and rows.keys() == control.keys(), "pairCoverage[].cut")
    own = {}
    for arc in arcs:
        own.setdefault(arc["from"], []).append(arc["id"])
    for c, row in rows.items():
        require(sorted(row["arcRefs"]) == sorted(own.get(c, ())), "pairCoverage[].arcRefs")
        joint_coverage(graphs, leaving[c], row, product.named)
    return product


__all__ = ["Product", "check_plan", "inspect_plan", "uncovered"]
