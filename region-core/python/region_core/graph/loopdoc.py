"""Describe aligned natural loops. The result is structure, not a proof."""
from ..canon import local_id
from .relate import Correspondence, Steps

KINDS = ("init", "guard", "body", "backedge", "progress", "exit", "frame")


def loop_gaps(graph):
    """Name each way a loop leaves the first supported shape."""
    gaps = []
    for x in graph.loops:
        at = graph.blocks[x["header"]]
        if len(x["entries"]) != 1:
            gaps.append(("loop-without-preheader", at))
        if len(x["latches"]) != 1:
            gaps.append(("multi-latch-loop", at))
        if len(x["exits"]) != 1:
            gaps.append(("multi-exit-loop", at))
        if sum(x["header"] in y["blocks"] for y in graph.loops) > 1:
            gaps.append(("nested-loop", at))
    return gaps


def loop_records(old, new, plan, pairs):
    steps = Steps(plan, old, new)
    relation = Correspondence(old, new, pairs)
    merges = relation.merges(steps)
    records = []
    if not old.loops or not new.loops:
        return records
    live = old.live(), new.live()
    for x in old.loops:
        y = next((y for y in new.loops if steps.blocks.get(x["header"]) == y["header"]), None)
        if y is None:
            continue
        a, b = x["header"], y["header"]

        def both(f):
            return dict(old=f(old, x), new=f(new, y))

        def crossing(g, loop, kind):
            inside = set(loop["blocks"])
            return [g.edges[e]["id"] for e in g.into[loop["header"]]
                    if (g.source(e) in inside) == (kind == "backedge") and g.source(e) in g.reachable]
        mates = {v: w for v, w in [*relation.phis.items(), *merges.items()]
                 if old.home_of(v) == a and new.home_of(w) == b}
        transfers = []
        for step, (start, left, right, end) in enumerate(steps.rows):
            if step in steps.phased or end != (a, b) or not left or not right:
                continue
            kind = "backedge" if old.source(left[-1]) in x["blocks"] else "entry"
            transfers.append(dict(
                kind=kind, old=old.edges[left[-1]]["id"], new=new.edges[right[-1]]["id"],
                values=[dict(port=old.name(v), old=old.name(old.incoming[v][left[-1]]),
                             new=new.name(new.incoming[w][right[-1]])) for v, w in mates.items()]))
        exits = [dict(old=[old.edges[e]["id"] for e in left], new=[new.edges[e]["id"] for e in right],
                      to=dict(old=old.blocks[end[0]], new=new.blocks[end[1]]))
                 for start, left, right, end in steps.rows
                 if start[0] in x["blocks"] and end[0] not in x["blocks"]]
        guard = next((dict(old=old.name(v), new=new.name(w), view=view) for v, w, view, e, f in steps.guards()
                      if old.source(e) == a or old.source(e) in x["blocks"]), None)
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


def meets(graphs, region, loop):
    """A region meets a loop when one of its operations or readers is inside."""
    for g, side, name in ((graphs[0], "source", "old"), (graphs[1], "target", "new")):
        blocks = {g.block_index[b] for b in loop["blocks"][name]}
        if any(g.home[i] in blocks for lo, hi in region[side]["coveredIds"] for i in range(lo, hi)):
            return True
    return False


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


def obligations(records, plan, old, new, regions, conclusion):
    """Export the seven kinds for each loop. P1 resolves none of them."""
    result = []
    for k, x in enumerate(records):
        inside = [{g.block_index[b] for b in x["blocks"][s]} for g, s in ((old, "old"), (new, "new"))]

        def touches(r):
            for g, side, blocks in ((old, "source", inside[0]), (new, "target", inside[1])):
                if any(g.home[i] in blocks for lo, hi in r[side]["coveredIds"] for i in range(lo, hi)):
                    return True
            return False
        body = [r["id"] for r in regions if touches(r)]
        for kind in KINDS:
            row = dict(kind=kind, loop=k, status="unresolved", at=x["header"], regions=[], ports=[],
                       structuralCheck=None, gaps=[])
            if kind in ("guard", "body", "backedge", "exit") and any(
                    gap["name"] == "phase-relation" for gap in plan["gaps"]):
                row["gaps"].append("phase-relation")
            if kind == "body":
                row["regions"] = body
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
            result.append(row)
    return result
