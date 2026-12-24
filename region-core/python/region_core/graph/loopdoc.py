"""Describe aligned natural loops. The result is structure, not a proof."""
from collections import Counter

from ..canon import digest, local_id, require
from .relate import Correspondence, Steps

KINDS = ("init", "guard", "body", "backedge", "progress", "exit", "frame")


def loop_gaps(graph):
    """Name each way a loop leaves the first supported shape."""
    gaps, depth = [], Counter(b for x in graph.loops for b in set(x["blocks"]))
    for x in graph.loops:
        at = graph.blocks[x["header"]]
        if len(x["entries"]) != 1:
            gaps.append(("loop-without-preheader", at))
        if len(x["latches"]) != 1:
            gaps.append(("multi-latch-loop", at))
        if len(x["exits"]) != 1:
            gaps.append(("multi-exit-loop", at))
        if depth[x["header"]] > 1:
            gaps.append(("nested-loop", at))
    return gaps


def unaligned_loops(old, new, steps):
    """Name each loop whose header runs against no header of the other side."""
    heads = {x["header"] for x in old.loops}, {x["header"] for x in new.loops}
    back = {}
    for a, b in steps.blocks.items():
        back.setdefault(b, set()).add(a)
    return [dict(name="unaligned-loop", old=old.blocks[a], new=None, blocks="coverage")
            for a in sorted(heads[0]) if steps.blocks.get(a) not in heads[1]] + [
                dict(name="unaligned-loop", old=None, new=new.blocks[b], blocks="coverage")
                for b in sorted(heads[1]) if not back.get(b, set()) & heads[0]]


def loop_records(old, new, plan, pairs):
    steps = Steps(plan, old, new)
    relation = Correspondence(old, new, pairs)
    merges = relation.merges(steps)
    records = []
    if not old.loops or not new.loops:
        return records
    live = old.live(), new.live()
    heads, joined = {y["header"]: y for y in reversed(new.loops)}, {}
    for v, w in [*relation.phis.items(), *merges.items()]:
        joined.setdefault((old.home_of(v), new.home_of(w)), {})[v] = w
    # Index the rows and guards once. Each loop then reads only its own.
    leaving, arriving, tests = {}, {}, {}
    for step, row in enumerate(steps.rows):
        leaving.setdefault(row[0][0], []).append((step, row))
        arriving.setdefault(row[3], []).append((step, row))
    for k, (v, w, view, e, _) in enumerate(steps.guards()):
        tests.setdefault(old.source(e), []).append((k, dict(old=old.name(v), new=new.name(w), view=view)))

    def within(table, blocks):
        return sorted((x for b in blocks for x in table.get(b, ())), key=lambda x: x[0])
    for x in old.loops:
        y = heads.get(steps.blocks.get(x["header"]))
        if y is None:
            continue
        a, b, inner = x["header"], y["header"], set(x["blocks"])

        def both(f):
            return dict(old=f(old, x), new=f(new, y))

        def crossing(g, loop, kind):
            inside = set(loop["blocks"])
            return [g.edges[e]["id"] for e in g.into[loop["header"]]
                    if (g.source(e) in inside) == (kind == "backedge") and g.source(e) in g.reachable]
        mates = joined.get((a, b), {})
        transfers = []
        for step, (start, left, right, end) in arriving.get((a, b), ()):
            if step in steps.phased or not left or not right:
                continue
            kind = "backedge" if old.source(left[-1]) in inner else "entry"
            transfers.append(dict(
                kind=kind, old=old.edges[left[-1]]["id"], new=new.edges[right[-1]]["id"],
                values=[dict(port=old.name(v), old=old.name(old.incoming[v][left[-1]]),
                             new=new.name(new.incoming[w][right[-1]])) for v, w in mates.items()]))
        exits = [dict(old=[old.edges[e]["id"] for e in left], new=[new.edges[e]["id"] for e in right],
                      to=dict(old=old.blocks[end[0]], new=new.blocks[end[1]]))
                 for _, (start, left, right, end) in within(leaving, inner) if end[0] not in inner]
        # The test that leaves the loop comes before a branch inside the body.
        leaves = [b for b in inner if any(old.target(e) not in inner for e in old.out[b])]
        guard = next((row for _, row in within(tests, leaves) or within(tests, inner)), None)
        carried = [dict(old=old.name(v), new=new.name(w), type=old.types[v]) for v, w in mates.items()]
        through, used = [], set()
        for v in sorted(live[0][a] - set(mates)):
            w = next((w for w in sorted(live[1][b]) if w not in used and relation.same(v, w, merges)), None)
            used.add(w)
            through.append(dict(old=old.name(v), new=None if w is None else new.name(w), type=old.types[v]))
        through += [dict(old=None, new=new.name(w), type=new.types[w])
                    for w in sorted(live[1][b] - set(mates.values()) - used)]
        records.append(dict(
            header=both(lambda g, z: g.blocks[z["header"]]),
            entries=both(lambda g, z: [g.blocks[p] for p in z["entries"]]),
            latches=both(lambda g, z: [g.blocks[p] for p in z["latches"]]),
            edges=dict(entry=both(lambda g, z: crossing(g, z, "entry")),
                       backedge=both(lambda g, z: crossing(g, z, "backedge"))),
            blocks=both(lambda g, z: [g.blocks[p] for p in z["blocks"]]),
            edgeTransfers=transfers, carried=carried, exitMap=exits, guard=guard, liveThrough=through,
            invariantCandidate=None, rankCandidate=None))
    return records


class Membership:
    """Which duties of which loops one region contributes to.

    An owned operation is one link. A region can also change only an edge, a
    guard or an observation, and then the place that reads it is the link.
    """

    def __init__(self, graphs, records):
        self.graphs = graphs
        self.inside, self.heads, self.loops = [], [], ({}, {})
        for k, x in enumerate(records):
            row = [{g.block_index[b] for b in x["blocks"][s]} for g, s in zip(graphs, ("old", "new"))]
            self.inside.append(row)
            self.heads.append([g.block_index[x["header"][s]] for g, s in zip(graphs, ("old", "new"))])
            for s in (0, 1):
                for b in row[s]:
                    self.loops[s].setdefault(b, set()).add(k)
        self.edges = [{e["id"]: k for k, e in enumerate(g.edges)} for g in graphs] if records else None

    def of(self, region):
        """Map a loop number to the kinds of its duties."""
        found = {}
        if not self.inside:
            return found

        def add(k, kind):
            found.setdefault(k, set()).add(kind)
        for s, (g, side, name) in enumerate(zip(self.graphs, ("source", "target"), ("old", "new"))):
            loops = self.loops[s]
            for lo, hi in region[side]["coveredIds"]:
                for i in range(lo, hi):
                    for k in loops.get(g.home[i], ()):
                        add(k, "body")
            for out in region["exits"][0]["outputs"]:
                v = g.lookup[out[name]]
                made = set() if v in g.const or g.value[v][0] == "entry" else loops.get(g.home_of(v), set())
                for use in out["uses"]:
                    here = set()
                    if use["kind"] in ("operand", "write"):
                        here = loops.get(g.home[g.index[use[name]]], set())
                        for k in here:
                            add(k, "body")
                    elif use["kind"] in ("edge", "guard"):
                        e = self.edges[s][use[name]]
                        a, b = loops.get(g.source(e), set()), loops.get(g.target(e), set())
                        here = a | b
                        for k in here:
                            if use["kind"] == "guard":
                                if k in a:
                                    add(k, "guard")
                            elif k not in a:
                                add(k, "init")
                            elif k not in b:
                                add(k, "exit")
                            else:
                                add(k, "backedge" if g.target(e) == self.heads[k][s] else "body")
                    for k in made - here:
                        # Code after the loop reads what the loop made.
                        add(k, "exit")
        return found


def progress_check(plan, old, new):
    """Every cycle of arcs must move both sides. This result is untrusted."""
    moves = {}
    for arc in plan["arcs"]:
        moves.setdefault(arc["from"], []).append(
            (arc["to"], bool(arc["oldRoute"]["edges"]), bool(arc["newRoute"]["edges"])))
    for s in (1, 2):
        # Remove the moving arcs of one side. Any cycle left stands still.
        succ = {a: [r[0] for r in rows if not r[s]] for a, rows in moves.items()}
        for root in succ:
            seen, todo = set(), list(succ[root])
            while todo:
                x = todo.pop()
                if x == root:
                    return "fail"
                if x not in seen:
                    seen.add(x)
                    todo.extend(succ.get(x, []))
    return "pass"


def discharge(kind, x, composition, old):
    """Name the part of the checked composition that resolves one duty.

    The composition is the input of the kernel-checked function theorem. Each
    duty points to the part that the theorem used, including each incoming
    or exiting edge and its successor relation.
    """
    index = {name: k for k, name in enumerate(old.blocks)}
    header = index[x["header"]["old"]]
    inner = sorted(index[b] for b in x["blocks"]["old"])
    relations, gamma, blocks = composition["relations"], composition["gamma"], composition["blocks"]

    def related(k):
        """The relation at the entry of a block. A memory composition also has a relation of the memories there."""
        registers = relations[gamma[k]]
        return [registers, composition["memories"][composition["entry"][k]]] if "entry" in composition else registers

    invariant = related(header)

    def proof(source, where, *parts):
        return dict(source=source, blocks=where, digest=digest(list(parts)))
    if kind in ("init", "backedge", "exit"):
        incoming = "entries" if kind == "init" else "latches"
        sources = inner if kind == "exit" else sorted(index[b] for b in x[incoming]["old"])
        require(len(composition["edgeProofs"]) == len(old.blocks), "composition.edgeProofs")
        transfers = [e for b in sources for e in composition["edgeProofs"][b] if [kind, header] in e["duties"]]
        after = sorted({index[e["to"]["old"]] for e in x["exitMap"]}) if kind == "exit" else []
        return proof("composition.edgeProofs", sorted({e["predecessor"] for e in transfers}),
                     kind, invariant, transfers, [related(k) for k in after])
    if kind == "guard":
        return proof("composition.blocks", [header], invariant, blocks[header])
    if kind == "body":
        return proof("composition.blocks", inner, invariant, [blocks[k] for k in inner])
    if kind == "frame" and "entry" in composition:
        # A memory composition has no kill set. Its relations say what can differ at the entry of each block.
        return proof("composition.entry", inner, invariant, [related(k) for k in inner])
    if kind == "frame":
        return proof("composition.kill", inner, invariant, composition["kill"])
    if composition["conclusion"] == "total_on_admissible_inputs":
        # The rank certificate of the old side. The kernel checked it inside the total theorem.
        return proof("composition.termination", inner, composition["termination"])
    # The default conclusion needs no rank: each step of the old side has its step of the new side.
    return proof("composition.synchronous-steps", inner, [blocks[k] for k in inner])


def obligations(records, plan, old, new, regions, conclusion, composition=None):
    """Export the seven kinds for each loop. Without a function theorem none of them is resolved.

    `composition` is the input of the theorem about the whole function, given
    only after the kernel checked that theorem. Each duty then names the part
    of it that resolves the duty. A gap that the search met and the theorem
    closed moves from `gaps` to `closedGaps`. The id of a duty does not
    depend on its status.

    Each duty lists the regions that its transfer, guard or body relies on.
    """
    result = []
    member, users = Membership((old, new), records), {}
    for r in regions:
        for k, kinds in member.of(r).items():
            for kind in kinds:
                users.setdefault((k, kind), []).append(r["id"])
    for k, x in enumerate(records):
        for kind in KINDS:
            row = dict(kind=kind, loop=k, status="unresolved", at=x["header"], regions=[], ports=[],
                       structuralCheck=None, gaps=[])
            if kind in ("guard", "body", "backedge", "exit") and any(
                    gap["name"] == "phase-relation" for gap in plan["gaps"]):
                row["gaps"].append("phase-relation")
            row["regions"] = users.get((k, kind), [])
            if kind in ("init", "backedge"):
                want = "entry" if kind == "init" else "backedge"
                row["ports"] = [dict(old=v["old"], new=v["new"], port=v["port"]) for t in x["edgeTransfers"]
                                if t["kind"] == want for v in t["values"]]
            if kind == "guard" and x["guard"]:
                row["ports"] = [dict(old=x["guard"]["old"], new=x["guard"]["new"], port="guard")]
            if kind == "exit":
                row["ports"] = [dict(old=c["old"], new=c["new"], port=c["old"]) for c in x["carried"]]
            if kind == "frame":
                row["ports"] = [dict(old=v["old"], new=v["new"], port=v["old"] or v["new"])
                                for v in x["liveThrough"]]
            if kind == "progress":
                row["structuralCheck"] = progress_check(plan, old, new)
                if conclusion == "total_on_admissible_inputs" and x["rankCandidate"] is None:
                    row["gaps"] = ["missing-rank"]
            row["id"] = local_id(row)
            row.update(evidence=None, closedGaps=[])
            if composition is not None:
                row.update(status="checked", evidence=discharge(kind, x, composition, old),
                           closedGaps=row["gaps"], gaps=[])
            result.append(row)
    return result
