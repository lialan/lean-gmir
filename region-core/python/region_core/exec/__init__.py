"""Execute an explicit input with the adapter semantics. No proof search."""
from contextvars import ContextVar
from ..canon import canonical

POISON = "poison"
_entry = ContextVar("execution_entry", default=None)


class Unsupported(ValueError):
    pass


def insert(old, value, write, width, guard=1):
    """Apply one location write. Laned locations hold tuples."""
    if _entry.get() is None:
        raise Unsupported("unbound write")
    lo, size = write["bitRange"] or (0, width)
    field = ((1 << size) - 1) << lo

    if write["otherwise"] == "unknown" and write["guard"] is not None:
        raise Unsupported("unknown value of an unselected lane")

    def one(was, new, selected):
        if not selected:
            return 0 if write["otherwise"] == "zero" and write["guard"] is not None else was
        if size == width:
            return new
        if POISON in (was, new):
            return POISON
        return was & ~field | (new << lo) & field
    if type(old) is not tuple:
        return one(old, value, guard == 1 if write["guard"] is not None else True)
    news = value if type(value) is tuple else (value,) * len(old)
    lanes = (1 << len(old)) - 1 if write["laneSet"] is None else write["laneSet"]
    result = []
    for k, (was, new) in enumerate(zip(old, news, strict=True)):
        if not lanes >> k & 1:
            result.append(was)
        else:
            result.append(one(was, new, guard >> k & 1 if write["guard"] is not None else True))
    return tuple(result)


def bits(ty):
    return int(ty[1:]) if ty[:1] == "i" and ty[1:].isdecimal() else None


def trap_test(semantics):
    """`traps(op, types, values)` of the adapter, if it has one. A trap is undefined behavior, not poison."""
    return getattr(semantics, "traps", None) or (lambda op, types, values: False)


def run(graph, inputs, semantics, *, limit=20000, record=None, visit=None):
    """Execute from entry. Return status, observations and edge counts.

    `record` maps a DefId to a list of the values it took, in order. `visit`
    receives the block index, the definitions and the locations at each block
    entry, after the phis.
    """
    if _entry.get() != canonical(inputs):
        raise Unsupported("unbound execution")
    traps = trap_test(semantics)
    env, state = {}, dict(inputs)
    hits = {}
    steps, block = 0, graph.entry
    exits = {}
    for k, x in enumerate(graph.exits):
        exits.setdefault(graph.block_index[x["block"]], []).append(k)

    def read(r):
        if "def" in r:
            return env[r["def"]]
        if "loc" in r:
            return state[r["loc"]]
        return int(r["imm"], 16)
    while True:
        if visit is not None:
            visit(block, env, state)
        for i in range(*graph.ranges[block]):
            ins = graph.instrs[i]
            if graph.is_phi[i]:
                continue
            steps += 1
            if steps > limit:
                return dict(status="limit", observed=None, edges=hits, steps=steps)
            if ins["effects"] and (ins["effects"]["events"] or ins["effects"]["unknowns"]):
                raise Unsupported(ins["opKey"])
            if ins["defs"]:
                if ins["opKey"] == "const":
                    values = (int(ins["reads"][0]["imm"], 16),)
                else:
                    f = semantics.function(ins["opKey"], tuple(ins["flags"]),
                                           tuple(r["type"] for r in ins["reads"]), tuple(ins["defs"]))
                    xs = [read(r) for r in ins["reads"]]
                    if traps(ins["opKey"], tuple(r["type"] for r in ins["reads"]), xs):
                        return dict(status="undefined", observed=None, edges=hits, steps=steps)
                    values = f(*xs)
                for k, v in enumerate(values):
                    env[f"{ins['id']}#{k}"] = v
                    if record is not None:
                        record.setdefault(f"{ins['id']}#{k}", []).append(v)
            for w in ins["writes"]:
                loc, width = w["location"], bits(w["value"]["type"]) or 32
                if w["bitRange"] or type(state.get(loc)) is tuple:
                    width = bits(graph.locations[loc])
                state[loc] = insert(state.get(loc, POISON), read(w["value"]), w, width,
                                    1 if w["guard"] is None else read(w["guard"]))
        if block in exits:
            return dict(status="done", edges=hits, steps=steps, state=state, observed={
                (n, o["slot"]): read(o["read"]) for n, k in enumerate(exits[block])
                for o in graph.exits[k]["observes"]}, exit=graph.exits[exits[block][0]]["kind"])
        if block in graph.ambiguous:
            raise Unsupported("ambiguous control at " + graph.blocks[block])
        taken = None
        for e in graph.out[block]:
            cond = graph.edges[e]["condition"]
            if cond is None:
                taken = e
            else:
                c = read(cond["read"])
                if c == POISON:
                    return dict(status="undefined", observed=None, edges=hits, steps=steps)
                if bool(c) == cond["when"]:
                    taken = e
            if taken is not None:
                break
        if taken is None or graph.target(taken) is None:
            return dict(status="stuck", observed=None, edges=hits, steps=steps)
        edge = graph.edges[taken]
        hits[edge["id"]] = hits.get(edge["id"], 0) + 1
        # The transfer is parallel: read every source before any assignment.
        values = [(t["def"], read(t["value"])) for t in edge["transfer"]]
        for d, v in values:
            env[d] = v
            if record is not None:
                record.setdefault(d, []).append(v)
        block = graph.target(taken)
