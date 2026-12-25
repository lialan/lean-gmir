"""Recompute which values two graphs must relate, from an explicit node map.

The aligner uses this module to list ports. The binding checker uses it to
reject a plan. It performs no search.
"""
from ..canon import RegionError, expand, require
from .model import write_form


def inert(ins):
    """No result, write or effect. Edges carry what such a terminator does."""
    return not ins["defs"] and not ins["writes"] and ins["effects"] is None


def only_traps(ins):
    """No effect, or no effect other than a trap. The statement of a region states the condition of a trap."""
    return not any(v for k, v in (ins["effects"] or {}).items() if k != "mayTrap")


def removable(ins, side):
    """An unread result is all that the program loses without this instruction.

    The source (side 0) can also lose a trap: source UB allows each target. The
    target cannot have a trap that the source does not have.
    """
    return (ins["effects"] is None or side == 0 and only_traps(ins)) and not ins["writes"] \
        and ins["valueIdentity"] == "structural"


def pairs_of(blocks, old, new):
    """Expand contextBlocks[] to instruction pairs and check every index."""
    result = []
    for block in blocks:
        left = [i for lo, hi in block["oldNodes"] for i in range(lo, hi)]
        right = [i for lo, hi in block["newNodes"] for i in range(lo, hi)]
        if block["map"] == "parallel":
            require(len(left) == len(right), "contextBlocks[].map")
            rows = list(zip(left, right))
        else:
            rows = [tuple(p) for p in block["map"]]
            require({a for a, _ in rows} == set(left) and {b for _, b in rows} == set(right),
                    "contextBlocks[].map")
        for a, b in rows:
            require(0 <= a < len(old.instrs) and 0 <= b < len(new.instrs), "contextBlocks[] range")
        result.extend(rows)
    return result


def exit_form(g, x):
    """What an exit does apart from the values: its operation and places."""
    i = x.get("instr")
    return None if i is None else g.instrs[g.index[i]]["opKey"], [o["read"].get("loc") for o in x["observes"]]


def trap_nodes(graphs, regions):
    """For `trap_gaps`: the old nodes of each region statement and the new nodes that the region owns."""
    old, new = graphs
    return [({i for k in ("coveredIds", "readOnlyIds") for i in expand(r["source"][k], len(old.instrs))},
             set(expand(r["target"]["coveredIds"], len(new.instrs)))) for r in regions]


def trap_gaps(graphs, pairs, steps, regions):
    """Operations that can trap must run under the same control in both programs.

    Whenever the new program reaches a paired operation, the old program must
    run a paired one in the same step. One new block can stand for several old
    blocks, and a route can run through it, so look at every arrival.

    The statement of a region covers the operands: if no old operation of the
    region traps, no new one does. That is useful only if the old operations
    run in the same step as the new ones, so their blocks follow the same rule.
    `regions` holds (old nodes, owned new nodes) of each region. A region whose
    old side cannot trap needs no rule: its statement has no such condition.
    """
    old, new = graphs
    if len(old.blocks) == len(new.blocks) == 1:
        return []

    def trapping(g, nodes):
        return [i for i in sorted(nodes) if (g.instrs[i]["effects"] or {}).get("mayTrap")]
    traps = [(a, b) for a, b in pairs if (new.instrs[b]["effects"] or {}).get("mayTrap")]
    changed = [(left, right) for left, right in ((trapping(old, a), trapping(new, b)) for a, b in regions) if left and right]
    if not traps and not changed:
        return []
    inside = {new.source(e) for _, _, right, _ in steps.rows for e in right[1:]}
    mates, sources = {}, {}
    for a, b in traps:
        mates.setdefault(b, set()).add(old.home[a])
    for x, y in steps.blocks.items():
        sources.setdefault(y, set()).add(x)

    def apart(a, b, homes):
        """The new operation b runs in another step than a, or some arrival at b has no old operation in `homes`."""
        here = new.home[b]
        return steps.blocks.get(old.home[a]) != here or here in inside or not sources[here] <= homes
    found = [(a, b) for a, b in traps if apart(a, b, mates[b])]
    for left, right in changed:
        homes = {old.home[a] for a in left}
        found += [(a, b) for b in right for a in left if apart(a, b, homes)]
    return [dict(name="may-trap", old=old.instrs[a]["id"], new=new.instrs[b]["id"], blocks="coverage") for a, b in found]


class Steps:
    """Aligned control steps recovered from the arcs of a plan."""

    def __init__(self, plan, old, new):
        self.graphs = old, new
        self.rows, self.blocks = [], {}
        self.gaps, self.phase_steps, self.phased = [], [], set()
        cuts = {c["id"]: c for c in plan["cuts"] if c["kind"] == "control"}
        self.cuts = cuts
        self.points = {key: (cut["oldPoint"], cut["newPoint"], cut.get("phase", "sync")) for key, cut in cuts.items()}
        for cut in cuts.values():
            if cut.get("phase", "sync") == "sync":
                self.pair(self.block(cut, "old"), self.block(cut, "new"))
        ids = [{e["id"]: k for k, e in enumerate(g.edges)} for g in (old, new)]
        seen = set()
        for arc in plan["arcs"]:
            require(arc["from"] in cuts and arc["to"] in cuts, "arcs[].from")
            here = [self.block(cuts[arc["from"]], s) for s in ("old", "new")]
            begin, finish = self.points[arc["from"]], self.points[arc["to"]]
            phased = begin[2] != "sync" or finish[2] != "sync" or any(
                0 in arc[key]["steps"] for key in ("oldRoute", "newRoute"))
            if phased:
                require(all(arc[key]["steps"] for key in ("oldRoute", "newRoute")), "missing phase step")
                self.gaps.append(dict(name="phase-relation", blocks="composition", old=arc["from"], new=arc["to"]))
            routes = []
            for g, table, name in ((old, ids[0], "oldRoute"), (new, ids[1], "newRoute")):
                route = arc[name]
                require(all(e in table for e in route["edges"]), f"arcs[].{name}.edges")
                edges = [table[e] for e in route["edges"]]
                require(sum(route["steps"]) == len(edges) and all(k >= 0 for k in route["steps"]),
                        f"arcs[].{name}.steps")
                routes.append(edges)
            require(len(arc["oldRoute"]["steps"]) == len(arc["newRoute"]["steps"]), "arcs[] steps")
            positions = [0, 0]
            events = [[], []]
            if phased:
                for s in (0, 1):
                    if not routes[s]:
                        require(begin[s] == finish[s], "stationary point changed")
            for n_old, n_new in zip(arc["oldRoute"]["steps"], arc["newRoute"]["steps"]):
                start = tuple(here)
                taken = []
                for s, (g, edges, n) in enumerate(((old, routes[0], n_old), (new, routes[1], n_new))):
                    part = edges[positions[s]:positions[s] + n]
                    positions[s] += n
                    for e in part:
                        require(g.source(e) == here[s], "arcs[] route is not connected")
                        here[s] = g.target(e)
                        require(here[s] is not None, "arcs[] route has no target")
                    taken.append(tuple(part))
                require(any(taken), "arcs[] has an empty step on both sides")
                row = (start, *taken, tuple(here))
                if phased:
                    detail = dict(arc=arc["id"], startCut=arc["from"], endCut=arc["to"],
                                  phases=[begin[2], finish[2]], offsets=list(positions))
                    for s, (side, g) in enumerate(zip(("old", "new"), self.graphs)):
                        visits = []
                        for e in taken[s]:
                            edge = g.edges[e]
                            log = [g.instrs[i]["id"] for i in range(*g.ranges[g.source(e)])
                                   if (g.instrs[i]["effects"] or {}).get("events")]
                            events[s].extend(log)
                            incoming = [dict(port=g.name(v), value=g.name(table[e]))
                                        for v, table in g.incoming.items() if e in table]
                            visits.append(dict(edge=edge["id"], guard=edge["condition"], events=log,
                                               incoming=incoming))
                        detail[side] = dict(block=g.blocks[start[s]], stationary=not taken[s], visits=visits)
                    self.phase_steps.append(detail)
                    self.phased.add(len(self.rows))
                else:
                    self.pair(*here)
                if phased or row not in seen:
                    seen.add(row)
                    self.rows.append(row)
            if phased:
                require(arc["eventRefs"] == dict(old=events[0], new=events[1]), "phase eventRefs")
            end = [self.block(cuts[arc["to"]], s) for s in ("old", "new")]
            require(here == end, "arcs[].to")

    def block(self, cut, side):
        g = self.graphs[side == "new"]
        point = cut[side + "Point"]
        require(point[0] == side and point[1] in g.block_index, "cuts[].point")
        return g.block_index[point[1]]

    def pair(self, a, b):
        require(self.blocks.setdefault(a, b) == b, "block paired twice")

    def guards(self):
        """Yield (old value, new value, view, old edge, new edge) per branch."""
        old, new = self.graphs
        for k, (_, left, right, _) in enumerate(self.rows):
            if k in self.phased:
                # Phase guards are independent symbolic conditions, not
                # necessarily predicates to compare at the same instant.
                continue
            x = [(e, old.conditions[e]) for e in left if old.conditions[e]]
            y = [(e, new.conditions[e]) for e in right if new.conditions[e]]
            if not x and not y:
                continue
            require(len(x) == len(y) == 1, "guardRefs need one branch per step")
            (e, (v, a)), (f, (w, b)) = x[0], y[0]
            yield v, w, "same" if a == b else "not", e, f

    def tails(self, side):
        """Edges of each straight chain from an aligned block to an exit.

        A chain that meets another aligned block needs an arc instead.
        """
        g, result = self.graphs[side], []
        starts = {row[0][side] for row in self.rows}
        paired = set(self.blocks.values() if side else self.blocks)
        for b in paired - starts:
            chain, seen = [], {b}
            while len(g.out[b]) == 1 and (t := g.target(g.out[b][0])) is not None and t not in seen | paired:
                seen.add(t)
                chain.append(g.out[b][0])
                b = t
            if not g.out[b]:
                result += chain
        return result

    def complete(self):
        """Each side must leave an aligned block along every one of its edges."""
        missing = []
        for s, g in enumerate(self.graphs):
            table = {}
            for row in self.rows:
                table.setdefault(row[0][s], set()).add(row[1 + s])
            paired = set(self.blocks) if s == 0 else set(self.blocks.values())
            ends = set(self.tails(s))
            for start in paired:
                if start not in table and (not g.out[start] or g.out[start][0] in ends):
                    continue
                todo = [(start, ())]
                rows = table.get(start, set())
                while todo:
                    b, prefix = todo.pop()
                    if prefix in rows and prefix:
                        continue
                    if not any(r[:len(prefix)] == prefix for r in rows):
                        if g.out[b]:
                            missing.append((g.side, g.blocks[b]))
                        continue
                    for e in g.out[b]:
                        if g.target(e) is None:
                            missing.append((g.side, g.blocks[b]))
                        else:
                            todo.append((g.target(e), prefix + (e,)))
            covered = set()
            for start in paired:
                covered.add(start)
            for row in self.rows:
                covered.update(g.target(e) for e in row[1 + s])
                covered.update(g.source(e) for e in row[1 + s])
            covered.update(g.target(e) for e in ends)
            missing.extend((g.side, g.blocks[b]) for b in g.order if b not in covered)
        return sorted(set(missing))


class Correspondence:
    """Value equality induced by paired nodes, literals and entry locations."""

    def __init__(self, old, new, context):
        self.old, self.new = old, new
        self.pairs = context
        self.paired = set(context)
        self.phis = {}
        for a, b in context:
            if old.is_phi[a] or new.is_phi[b]:
                require(old.is_phi[a] and new.is_phi[b], "contextBlocks[] phi pair")
                self.phis[old.results[a][0]] = new.results[b][0]

    def same(self, o, n, merges):
        old, new = self.old, self.new
        if o in old.const or n in new.const:
            return o in old.const and n in new.const and old.const[o] == new.const[n]
        x, y = old.value[o], new.value[n]
        if x[0] != y[0] or old.types[o] != new.types[n]:
            return False
        if x[0] == "entry":
            return x[1] == y[1]
        if x[0] == "merge":
            return merges.get(o) == n
        if x[0] in ("instr", "write"):
            return x[2] == y[2] and (x[1], y[1]) in self.paired
        return False

    def merges(self, steps):
        """Logical merges pair by location at paired blocks."""
        table = {}
        for a, b in steps.blocks.items():
            for loc, v in self.old.merges[a].items():
                w = self.new.merges[b].get(loc)
                if w is not None and self.old.value[v][:2] == ("merge", a) and self.new.value[w][:2] == ("merge", b):
                    table[v] = w
        return table

    def check_nodes(self):
        """Every paired node has the same operation, flags, types and effects."""
        for a, b in self.pairs:
            x, y = self.old.instrs[a], self.new.instrs[b]
            require((a in self.old.reach_instr) == (b in self.new.reach_instr),
                    f"contextBlocks[] reachability at {x['id']} and {y['id']}")
            fields = ("opKey", "flags", "valueIdentity", "defs", "effects")
            for f in fields:
                require(x[f] == y[f], f"contextBlocks[] {f} at {x['id']} and {y['id']}")
            require(x.get("semanticOrigin", {}).get("model") == y.get("semanticOrigin", {}).get("model"),
                    "contextBlocks[] semanticOrigin")
            # A resolved operand can be a literal on one side and a place that
            # holds this literal on the other. `demands` compares the values.
            resolved = x["opKey"] != "const" and self.old.operands[a] is not None and self.new.operands[b] is not None
            require([r["type"] for r in x["reads"]] == [r["type"] for r in y["reads"]]
                    and (resolved or [r.get("imm") for r in x["reads"]] == [r.get("imm") for r in y["reads"]]),
                    f"contextBlocks[] reads at {x['id']}")
            require([write_form(w) for w in x["writes"]] == [write_form(w) for w in y["writes"]],
                    f"contextBlocks[] writes at {x['id']}")
        mates = {}
        for a, b in self.pairs:
            if self.old.instrs[a]["valueIdentity"] == "unique":
                require(mates.setdefault(("old", a), b) == b and mates.setdefault(("new", b), a) == a,
                        f"contextBlocks[] unique definition {self.old.instrs[a]['id']}")

    def demands(self, steps):
        """Yield every value pair that the unchanged context relies on."""
        old, new = self.old, self.new
        merges = self.merges(steps)
        for a, b in self.pairs:
            x = old.instrs[a]
            if inert(x) or old.is_phi[a]:
                continue
            if a not in old.reach_instr or b not in new.reach_instr:
                continue
            for k, (o, n) in enumerate(zip(old.operands[a], new.operands[b], strict=True)):
                yield o, n, dict(kind="operand", old=x["id"], new=new.instrs[b]["id"], index=k), "same"
            for k in range(len(x["writes"])):
                o, n = (g.lookup.get(f"{g.instrs[i]['id']}!{k}") for g, i in ((old, a), (new, b)))
                if o in old.write_info and n in new.write_info:
                    for j, (p, q) in enumerate(zip(old.write_info[o], new.write_info[n], strict=True)):
                        require((p is None) == (q is None), f"contextBlocks[] writes at {x['id']}")
                        if p is not None:
                            yield p, q, dict(kind="write", old=x["id"], new=new.instrs[b]["id"], index=3*k + j), "same"
        mates = {**self.phis, **merges}
        arrivals = {}
        for k, (_, left, right, end) in enumerate(steps.rows):
            arrivals.setdefault(end, []).append((left, right, k in steps.phased))
        for v, w in mates.items():
            c, d = old.home_of(v), new.home_of(w)
            if c not in old.reachable and d not in new.reachable:
                continue
            require(steps.blocks.get(c) == d, "contextBlocks[] phi block " + old.name(v))
            rows = arrivals.get((c, d), [])
            for s, (g, x) in enumerate(((old, v), (new, w))):
                # Each way into the block must be the end of an aligned step.
                need = {e for e in g.into[g.home_of(x)] if g.source(e) in g.reachable}
                require(need <= {r[s][-1] for r in rows if r[s]}, "contextBlocks[] phi edges " + g.name(x))
            for left, right, phased in rows:
                if phased or not left or not right:
                    # The moving transfer and the stationary identity are
                    # separate premises of the recorded phase transition.
                    continue
                o, n = old.incoming[v].get(left[-1]), new.incoming[w].get(right[-1])
                require(o is not None and n is not None, "missing edge transfer")
                yield o, n, dict(kind="edge", old=old.edges[left[-1]]["id"], new=new.edges[right[-1]]["id"],
                                 port=old.name(v)), "same"
        seen = set()
        for o, n, view, e, f in steps.guards():
            if (o, n, view) not in seen:
                seen.add((o, n, view))
                yield o, n, dict(kind="guard", old=old.edges[e]["id"], new=new.edges[f]["id"]), view
        for k, (x, y) in self.exits(steps):
            for (slot, o), (_, n) in zip(old.observed[x], new.observed[y], strict=True):
                yield o, n, dict(kind="observation", exit=k, slot=slot), "same"

    def chain(self, g, b, heads):
        """Blocks reached from b along single edges before another aligned block."""
        blocks = [b]
        while len(g.out[b]) == 1 and (t := g.target(g.out[b][0])) is not None and t not in heads and t not in blocks:
            blocks.append(t)
            b = t
        return blocks

    def exits(self, steps):
        """Pair exits of aligned blocks in order, with equal observation slots."""
        old, new = self.old, self.new
        heads = set(steps.blocks), set(steps.blocks.values())
        for a, b in steps.blocks.items():
            rows = []
            for g, start, stop in ((old, a, heads[0]), (new, b, heads[1])):
                where = self.chain(g, start, stop)
                rows.append([k for k, x in enumerate(g.exits) if g.block_index[x["block"]] in where])
            if len(rows[0]) != len(rows[1]):
                raise RegionError("exits are not paired")
            for x, y in zip(*rows):
                p, q = old.exits[x], new.exits[y]
                require(exit_form(old, p) == exit_form(new, q), "exits[] terminator")
                require(p["kind"] == q["kind"] and [(o["slot"], o["type"]) for o in p["observes"]]
                        == [(o["slot"], o["type"]) for o in q["observes"]], "exits[] observation slots")
                yield p["id"], (x, y)
