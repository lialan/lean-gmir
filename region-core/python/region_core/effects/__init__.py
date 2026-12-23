"""Backward demand over locations with bit ranges, lane sets and guards.

A conditional write keeps the old destination wherever the guard may be
false. Only a definite, unguarded write removes the earlier source.
"""
from ..canon import require
from ..graph import model
from ..graph.loopdoc import loop_gaps
from ..storage import ALIAS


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


# Copies pass each bit and lane through. Any other operation widens.
COPIES = ("copy", "COPY")


def backward(graph, starts, *, lanes=1, width=32):
    """Find every source that the reads in `starts` depend on.

    `starts` lists (block, read, need). A need is (bits, lanes), both masks.
    The state of a point maps a DefId or a location to its need, so both forms
    of a program follow one rule. Needs only grow and both masks are finite,
    so the worklist ends. A shared definition joins its needs and is expanded
    once for each visit of its block.

    This walk reads the document alone. It repeats none of the resolution in
    `Graph.sources`, so the checker can compare the two.
    """
    sources, gaps = {}, set()
    state = {}
    todo, queued = [], set()

    def full(read):
        return ((1 << (model.width(read["type"]) or width)) - 1, lanes)

    def join(table, key, need):
        old = table.get(key, (0, 0))
        new = (old[0] | need[0], old[1] | need[1])
        table[key] = new
        return new != old

    def need_read(table, read, need):
        if "imm" in read:
            return False
        return join(table, ("def", read["def"]) if "def" in read else ("loc", read["loc"]), need)

    def visit(b):
        if b not in queued:
            queued.add(b)
            todo.append(b)

    def note(kind, name, need):
        join(sources, (kind, name), need)
    for b, read, need in starts:
        need_read(state.setdefault(b, {}), read, need or full(read))
        visit(b)
    done = set()
    while todo:
        b = todo.pop()
        queued.discard(b)
        live = dict(state.get(b, {}))
        start, end = graph.ranges[b]
        for i in range(end - 1, start - 1, -1):
            ins = graph.instrs[i]
            if ins["opKey"] == "phi":
                break
            effects = ins["effects"] or {}
            wanted = []
            for k in range(len(ins["writes"]) - 1, -1, -1):
                w = ins["writes"][k]
                at = "loc", w["location"]
                if at not in live:
                    continue
                place = model.width(graph.locations[w["location"]]) or width
                value, old, guarded = write_transfer(w, live.pop(at), place)
                if old:
                    live[at] = old
                if value:
                    name = f"{ins['id']}!{k}"
                    note("write", name, value)
                    need_read(live, w["value"], value)
                    if guarded:
                        note("guard", name, value)
                        need_read(live, w["guard"], full(w["guard"]))
                        if w["otherwise"] == "unknown":
                            gaps.add((ins["id"], "unknown-inactive-lanes"))
                    wanted.append(None)
            for k in range(len(ins["defs"])):
                if need := live.pop(("def", f"{ins['id']}#{k}"), None):
                    wanted.append(need)
            if wanted:
                exact = wanted[0] if ins["opKey"] in COPIES and len(wanted) == len(ins["reads"]) == 1 else None
                for r in ins["reads"]:
                    need_read(live, r, exact or full(r))
                for loc in effects.get("mayRead", ()):
                    join(live, ("loc", loc), ((1 << (model.width(graph.locations.get(loc, "")) or width)) - 1, lanes))
                if effects.get("events"):
                    gaps.add((ins["id"], "unmodeled-effect"))
            for loc in (*effects.get("mayWrite", ()), *effects.get("mustWrite", ())):
                if ("loc", loc) in live or loc == "*":
                    note("may-write", ins["id"], ((1 << width) - 1, lanes))
                    gaps.add((ins["id"], "unknown-effect"))
            if effects.get("unknowns"):
                gaps.add((ins["id"], "unknown-effect"))
        if b == graph.entry:
            for (kind, loc), need in live.items():
                if kind == "loc":
                    note("entry", loc, need)
        for e in graph.into[b]:
            p = graph.source(e)
            if p not in graph.reachable:
                continue
            edge, table = graph.edges[e], state.setdefault(p, {})
            transfer = {("def", t["def"]): t["value"] for t in edge["transfer"]}
            changed = p not in done
            for key, need in live.items():
                if key in transfer:
                    changed |= need_read(table, transfer[key], need)
                elif key[0] == "loc" or not graph.is_phi_name(key[1], b):
                    changed |= join(table, key, need)
            # A value also depends on the branch that leads to it.
            for f in graph.out[p]:
                if cond := graph.edges[f]["condition"]:
                    changed |= need_read(table, cond["read"], full(cond["read"]))
            if changed:
                visit(p)
        done.add(b)
    for u in graph.doc["unknowns"]:
        gaps.add((u["at"], u["kind"]))
    return [(*key, *need) for key, need in sorted(sources.items())], sorted(gaps, key=str)


def demand(graph, location, *, lanes=1, width=32, at=None):
    """Find the sources of a read of `location` at the end of one block.

    Without `at` the read stands at every exit. Return (sources, gaps). A
    source is (kind, name, bits, lanes). Unknown effects are gaps.
    """
    ends = [at] if at is not None else [graph.block_index[x["block"]] for x in graph.exits]
    require(ends, "exits")
    need = (1 << (model.width(graph.locations.get(location, "")) or width)) - 1, lanes
    return backward(graph, [(b, dict(loc=location), need) for b in ends], lanes=lanes, width=width)


def observed_entries(graph):
    """Entry locations that the observations depend on, from the text alone."""
    starts = [(graph.block_index[x["block"]], o["read"], None) for x in graph.exits for o in x["observes"]
              if graph.block_index[x["block"]] in graph.reachable]
    lanes = 1
    for ins in graph.instrs:
        for w in ins["writes"]:
            lanes |= w["laneSet"] or 0
    # One more lane stands for every lane that no write names.
    lanes |= lanes + 1
    return {n for k, n, *_ in backward(graph, starts, lanes=lanes)[0] if k == "entry"}


def summary_gaps(graph):
    """Name each effect the pure profile does not model."""
    gaps = []
    for ins in graph.instrs:
        if any(w["guard"] is not None and w["otherwise"] == "unknown" for w in ins["writes"]):
            gaps.append(("unknown-inactive-lanes", ins["id"]))
        effects = ins["effects"]
        if effects is None:
            continue
        for event in effects["events"]:
            gaps.append(("volatile-effect" if event.get("volatile") else
                         event["kind"] if event["kind"].endswith("-effect") else "memory-effect", ins["id"]))
        gaps.extend((u, ins["id"]) for u in effects["unknowns"])
        if not effects["events"] and not effects["unknowns"] and any(
                effects.get(k) for k in ("mayRead", "mayWrite", "mustWrite", "guardedWrites")):
            # The graph resolves reads and `writes`, never these summaries.
            gaps.append(("unmodeled-effect", ins["id"]))
    return gaps


def region_effects(graphs, nodes, outputs):
    """Gaps and constraints that the operations of one region imply.

    `nodes` holds the owned and copied operations of each side. `outputs`
    holds the value pairs. Closure records this result and the checker derives
    it again.

    An operation that can trap adds no gap. The statement of the region has the
    condition of each one (`header` of the syntax), and `trap_gaps` compares
    the control that leads to them.
    """
    gaps, constraints = [], []

    def at(s, i):
        return dict(old=None if s else graphs[s].instrs[i]["id"], new=graphs[s].instrs[i]["id"] if s else None)
    # The value of a location in the graph can be wrong, so the inputs and the outputs of a region can be wrong too.
    if any(u["kind"] == ALIAS for g in graphs for u in g.doc["unknowns"]):
        gaps.append(dict(name=ALIAS, blocks="statement", old=None, new=None))
    for s, g in enumerate(graphs):
        for i in sorted(nodes[s]):
            effects = g.instrs[i]["effects"]
            if g.instrs[i]["valueIdentity"] == "unique" or effects and (effects["events"] or effects["unknowns"]):
                name = (effects or {}).get("unknowns") or ["nondeterministic-value"]
                gaps.append(dict(name=name[0], blocks="statement", **at(s, i)))
            elif effects and effects.get("mayTrap"):
                constraints.append(dict(name="no-new-trap", state="checked", **at(s, i)))
    if not nodes[0] and not nodes[1]:
        # The port pairs two context values. Their definitions need a model.
        for s, g in enumerate(graphs):
            i = g.producer(outputs[0][s])
            effects = i is not None and g.instrs[i]["effects"]
            if effects and effects["unknowns"]:
                gaps.append(dict(name=effects["unknowns"][0], blocks="statement", **at(s, i)))
    return gaps, constraints


def function_gaps(graphs):
    """Gaps that the two graphs alone imply. A checker can list them again."""
    gaps = []
    for s, g in enumerate(graphs):
        rows = [(name, at, "function") for name, at in summary_gaps(g)]
        rows += [(u["kind"], u["at"], "function") for u in g.doc["unknowns"]]
        rows += [("ambiguous-control", g.blocks[b], "function") for b in g.ambiguous]
        if g.irreducible:
            rows.append(("irreducible-loop", g.blocks[g.irreducible[0][0]], "function"))
        rows += [(name, at, "function") for name, at in loop_gaps(g)]
        if g.loops:
            # The seven loop obligations stay open until an induction proof.
            rows.append(("loop-induction", g.blocks[g.loops[0]["header"]], "composition"))
        gaps += [dict(name=name, old=None if s else at, new=at if s else None, blocks=blocks) for name, at, blocks in rows]
    return gaps
