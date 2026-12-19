"""Backward demand over locations with bit ranges, lane sets and guards.

A conditional write keeps the old destination wherever the guard may be
false. Only a definite, unguarded write removes the earlier source.
"""
from ..canon import require
from ..graph.loopdoc import loop_gaps


def write_transfer(write, demand, width, *, guard_value=None):
    """Split a demand at one write of the same location.

    `demand` is (bits, lanes), both masks. Return the demand on the written
    value, the demand on the old destination and whether the guard is needed.
    `guard_value` is a mask only when an adapter proved it constant.
    """
    bits, lanes = demand
    lo, size = write["bitRange"] or (0, width)
    covered = ((1 << size) - 1) << lo
    selected = lanes if write["laneSet"] is None else lanes & write["laneSet"]
    if not bits & covered or not selected:
        return None, demand, False
    value = ((bits & covered) >> lo, selected)
    old_bits = bits & ~covered
    old = (old_bits, lanes) if old_bits else None
    missed = lanes & ~selected
    if missed:
        old = (bits, lanes)
    guarded = write["guard"] is not None
    if guarded:
        keeps = write["otherwise"] != "zero"
        if guard_value is not None:
            value = (value[0], selected & guard_value) if selected & guard_value else None
            keeps = keeps and bool(selected & ~guard_value)
        if keeps:
            old = (bits, lanes)
    return value, old, guarded


def demand(graph, location, *, lanes=1, width=32, at=None):
    """Find the sources needed for a final read of `location`.

    Iterate backward over blocks to a fixed point. Return (sources, gaps).
    A source is (kind, name, bits, lanes). Unknown effects are gaps.
    """
    full = ((1 << width) - 1, lanes)
    sources, gaps = {}, set()
    state = [{} for _ in graph.blocks]
    ends = [at] if at is not None else [graph.block_index[x["block"]] for x in graph.exits]
    require(ends, "exits")
    todo = []
    for b in ends:
        state[b][location] = full
        todo.append(b)

    def join(table, loc, need):
        old = table.get(loc, (0, 0))
        new = (old[0] | need[0], old[1] | need[1])
        table[loc] = new
        return new != old

    def note(kind, name, need):
        old = sources.get((kind, name), (0, 0))
        sources[kind, name] = (old[0] | need[0], old[1] | need[1])
    while todo:
        b = todo.pop()
        live = dict(state[b])
        start, end = graph.ranges[b]
        for i in range(end - 1, start - 1, -1):
            ins = graph.instrs[i]
            effects = ins["effects"] or {}
            for w in reversed(ins["writes"]):
                loc = w["location"]
                if loc not in live:
                    continue
                value, old, guarded = write_transfer(w, live.pop(loc), width)
                if old:
                    live[loc] = old
                if value:
                    note("write", f"{ins['id']}!{ins['writes'].index(w)}", value)
                    if guarded:
                        note("guard", f"{ins['id']}!{ins['writes'].index(w)}", value)
                    reads = [w["value"], *([w["guard"]] if guarded else []), *ins["reads"]]
                    for r in reads:
                        if "loc" in r:
                            join(live, r["loc"], full)
            for loc in effects.get("mayWrite", []):
                if loc in live or loc == "*":
                    note("may-write", ins["id"], full)
                    gaps.add((ins["id"], "unknown-effect"))
            if effects.get("unknowns"):
                gaps.add((ins["id"], "unknown-effect"))
        if b == graph.entry:
            for loc, need in live.items():
                note("entry", loc, need)
        for e in graph.into[b]:
            p = graph.source(e)
            if p not in graph.reachable:
                continue
            changed = False
            for loc, need in live.items():
                changed |= join(state[p], loc, need)
            cond = graph.edges[e]["condition"]
            if cond and "loc" in cond["read"]:
                changed |= join(state[p], cond["read"]["loc"], full)
            if changed:
                todo.append(p)
    for u in graph.doc["unknowns"]:
        gaps.add((u["at"], u["kind"]))
    return ([(k, n, b, l) for (k, n), (b, l) in sorted(sources.items())], sorted(gaps))


def summary_gaps(graph):
    """Name each effect the pure profile does not model."""
    gaps = []
    for ins in graph.instrs:
        effects = ins["effects"]
        if effects is None:
            continue
        for event in effects["events"]:
            gaps.append(("volatile-effect" if event.get("volatile") else
                         event["kind"] if event["kind"].endswith("-effect") else "memory-effect", ins["id"]))
        gaps.extend((u, ins["id"]) for u in effects["unknowns"])
    return gaps


def region_effects(graphs, nodes, outputs, views):
    """Gaps and constraints that the operations of one region imply.

    `nodes` holds the owned and copied operations of each side. `outputs`
    holds the value pairs. Closure records this result and the checker derives
    it again.
    """
    gaps, constraints = [], []
    branches = len(graphs[1].blocks) > 1

    def at(s, i):
        return dict(old=None if s else graphs[s].instrs[i]["id"], new=graphs[s].instrs[i]["id"] if s else None)
    for s, g in enumerate(graphs):
        for i in sorted(nodes[s]):
            effects = g.instrs[i]["effects"]
            if g.instrs[i]["valueIdentity"] == "unique" or effects and (effects["events"] or effects["unknowns"]):
                name = (effects or {}).get("unknowns") or ["nondeterministic-value"]
                gaps.append(dict(name=name[0], blocks="statement", **at(s, i)))
            elif effects and effects.get("mayTrap"):
                constraints.append(dict(name="no-new-trap", state="unresolved" if s and branches else "checked",
                                        **at(s, i)))
                if s and branches:
                    gaps.append(dict(name="may-trap", blocks="statement", **at(s, i)))
    if not nodes[0] and not nodes[1]:
        # The port pairs two context values. Their definitions need a model.
        for s, g in enumerate(graphs):
            i = g.producer(outputs[0][s])
            effects = i is not None and g.instrs[i]["effects"]
            if effects and effects["unknowns"]:
                gaps.append(dict(name=effects["unknowns"][0], blocks="statement", **at(s, i)))
    if "not" in views:
        gaps.append(dict(name="guard-inverted", old=None, new=None, blocks="statement"))
    return gaps, constraints


def function_gaps(graphs):
    """Gaps that the two graphs alone imply. A checker can list them again."""
    gaps = []
    for s, g in enumerate(graphs):
        rows = [(name, at, "function") for name, at in summary_gaps(g)]
        rows += [(u["kind"], u["at"], "function") for u in g.doc["unknowns"]]
        if g.irreducible:
            rows.append(("irreducible-loop", g.blocks[g.irreducible[0][0]], "function"))
        rows += [(name, at, "function") for name, at in loop_gaps(g)]
        if g.loops:
            # The seven loop obligations stay open until an induction proof.
            rows.append(("loop-induction", g.blocks[g.loops[0]["header"]], "composition"))
        gaps += [dict(name=name, old=None if s else at, new=at if s else None, blocks=blocks) for name, at, blocks in rows]
    return gaps
