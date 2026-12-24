"""Deterministic stepper for FlowGraph/v1 and the differential run.

Results are untrusted. They serve as an oracle for tests and as a source of
witnesses. An adapter supplies every operation through `semantics.function`.
"""
from collections import Counter
from itertools import product
import random

from ..statement import postorder

POISON = "poison"


class Unsupported(ValueError):
    pass


def insert(old, value, write, width, guard=1):
    """Apply one location write. Laned locations hold tuples."""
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


def straight(graph):
    return (len(graph.blocks) == 1 and not graph.edges and not graph.write_info and len(graph.exits) == 1)


def sweep(graph, rows, semantics, keep=0):
    """Evaluate a straight line for many inputs, one operation at a time.

    Return the observations, the sample bank and one flag for each row that traps.
    """
    traps, trapped = trap_test(semantics), [False] * len(rows)
    table = [None] * len(graph.value)
    for v, (kind, a, _) in enumerate(graph.value):
        if v in graph.const:
            table[v] = [int(graph.const[v][1], 16)] * len(rows)
        elif kind == "entry":
            table[v] = [row.get(a, POISON) for row in rows]
    for i in range(len(graph.instrs)):
        ins = graph.instrs[i]
        if ins["effects"] and (ins["effects"]["events"] or ins["effects"]["unknowns"]):
            raise Unsupported(ins["opKey"])
        if not ins["defs"] or ins["opKey"] == "const":
            continue
        f = semantics.function(ins["opKey"], tuple(ins["flags"]), tuple(r["type"] for r in ins["reads"]),
                               tuple(ins["defs"]))
        columns = list(zip(*[table[v] for v in graph.operands[i]]))
        types = tuple(r["type"] for r in ins["reads"])
        for r, xs in enumerate(columns):
            trapped[r] = trapped[r] or traps(ins["opKey"], types, xs)
        answers = [f(*xs) for xs in columns]
        for k, v in enumerate(graph.results[i]):
            table[v] = [a[k] for a in answers]
    observed = [{(0, slot): table[v][r] for slot, v in graph.observed[0]} for r in range(len(rows))]
    bank = {graph.name(v): tuple(column[-keep:]) for v, column in enumerate(table) if column} if keep else {}
    return observed, bank, trapped


def sample_rows(inputs, count, seed=0):
    """Corner values first, with the first input varying fastest, then random.

    Half of the random rows use small values so that counted loops finish.
    """
    widths = []
    for x in inputs:
        w = bits(x["type"])
        if w is None:
            raise Unsupported("input type " + x["type"])
        widths.append(w)
    corners = [list(dict.fromkeys([0, 1 % (1 << w), (1 << w) - 1, 1 << (w - 1)])) for w in widths]
    rows = []
    for combination in product(*reversed(corners[:3])):
        fixed = list(reversed(combination))
        fixed += [corners[k][len(rows) % len(corners[k])] for k in range(3, len(widths))]
        rows.append(fixed)
    rng = random.Random(seed)
    for k in range(count):
        rows.append([rng.randrange(min(64, 1 << w)) if k % 2 == 0 else rng.getrandbits(w) for w in widths])
    return [{x["location"]: v for x, v in zip(inputs, row, strict=True)} for row in rows]


def limits(graphs, semantics):
    """The operand limits that the semantics names, for the operands that are not constants."""
    limit = getattr(semantics, "limit", None)
    found = set()
    for g in graphs if limit else ():
        for i in g.reach_instr:  # Another instruction has no operands.
            ins = g.instrs[i]
            at = limit(ins["opKey"], tuple(ins["defs"]))
            if at and g.operands[i][at[0]] not in g.const:
                found.add(at[1])
    return sorted(found)


def read_by(graph, i):
    """The entry locations that instruction `i` depends on through data, with their distances."""
    found, seen, level, distance = {}, set(), list(graph.operands[i]), 0
    while level:
        after = []
        for v in level:
            if v in seen:
                continue
            seen.add(v)
            kind, a, _ = graph.value[v]
            if kind == "entry":
                found[a] = distance
            elif kind == "write":
                after += [x for x in graph.write_info[v] if x is not None]
            elif v in graph.incoming:
                after += graph.incoming[v].values()
            elif kind == "instr":
                after += graph.operands[a]
        level, distance = after, distance + 1
    return found


def related_inputs(inputs, graphs, count=3, budget=32):
    """Positions of the inputs for the boundary rows, in their order.

    With more than `count` inputs, those come first that a changed operation reads: a kind of operation that
    one function has more often than the other, for example with a new flag. The rarest kind comes first,
    then the nearest input. `budget` limits the operations that this function follows.
    """
    if len(inputs) <= count:
        return list(range(len(inputs)))

    def kind(ins):
        return (ins["opKey"], *ins["flags"], None, *ins["defs"], None, *(r["type"] for r in ins["reads"]))
    totals = [Counter(kind(g.instrs[i]) for i in g.reach_instr if g.operands[i]) for g in graphs]
    changed = []
    for side, g in enumerate(graphs):
        for i in g.reach_instr:
            own, other = (t[kind(g.instrs[i])] for t in (totals[side], totals[1 - side]))
            if g.operands[i] and own > other:
                changed.append((own, side, i))
    rank = {}
    for own, side, i in sorted(changed)[:budget]:
        for location, distance in read_by(graphs[side], i).items():
            rank[location] = min(rank.get(location, (own, distance)), (own, distance))
    order = sorted(range(len(inputs)), key=lambda k: (rank.get(inputs[k]["location"], (float("inf"), 0)), k))
    return sorted(order[:count])


def boundary_rows(inputs, graphs, semantics=None):
    """Rows between the unsigned and the signed limit of a width.

    One input is the sign bit of a narrower type of the functions, or half of the signed limit. The other
    inputs are 2. If an operand has a limit, one more input goes through the values next to that limit.
    A function with only one input gets these values in it.

    The last rows have a signed limit with minus one, for the overflow of a signed division, and the largest
    signed or unsigned value, for a sum that wraps. There, the other inputs are 2 or their largest value, so that
    a comparison with the sum can take both branches.
    """
    types = {t for g in graphs for i in g.instrs for t in (*i["defs"], *(r["type"] for r in i["reads"]))}
    signs = {7, 15, 31, *(w - 1 for w in map(bits, types) if w)}
    widths = [bits(x["type"]) for x in inputs]
    first = [(i, widths[i]) for i in related_inputs(inputs, graphs)]
    rows = [[1 << k if j == i else 2 % (1 << v) for j, v in enumerate(widths)]
            for i, w in first for k in sorted({*signs, w - 2}) if 0 <= k < w - 1]
    near = dict.fromkeys(n for top in limits(graphs, semantics) for n in (1, top - 1, top, top + 1))
    rows += [[x if j == i else n if j == k else 2 % (1 << v) for j, v in enumerate(widths)]
             for i, w in first for k, u in first if i != k
             for n in near for x in dict.fromkeys((1, 1 << max(w - 2, 0))) if n < 1 << u]
    if len(widths) == 1:
        rows += [[n] for n in near if n < 1 << widths[0]]
    rows += [[1 << k if j == i else (1 << v) - 1 for j, v in enumerate(widths)]
             for i, w in first for k in sorted(signs) if k < w]
    rows += [[top if j == i else rest for j, rest in enumerate(others)]
             for i, w in first for top in ((1 << w - 1) - 1, (1 << w) - 1)
             for others in ([2 % (1 << v) for v in widths], [(1 << v) - 1 for v in widths])]
    # The semantics can name patterns of an operation. Each input takes each of them, with an equal other input
    # and with some different ones. The last input also changes, because it can be the condition.
    corners = getattr(semantics, "corners", lambda key, types: [])
    special = list(dict.fromkeys(x for g in graphs for i in g.instrs for x in corners(
        i["opKey"], tuple(r["type"] for r in i["reads"]))))
    rows += [[(x if j == i else y) % (1 << v) for j, v in enumerate(widths)] for i, _ in first
             for x, after in zip(special, special[1:] + special[:1]) for y in dict.fromkeys((x, 0, 1, after))]
    return [{x["location"]: v for x, v in zip(inputs, row, strict=True)} for row in rows]


def common(a, b):
    """The entries (sample, old value, new value) that both sides have. None: the run did not reach the value."""
    return [(k, x, y) for k, (x, y) in enumerate(zip(a, b)) if x is not None and y is not None]


def refines(old, new):
    return old == POISON or old == new


def difference(x, y):
    """The slot and the two values at which the target run `y` breaks the contract with the source run `x`, or None."""
    if x["status"] != "done" or y["status"] == "limit":
        return None
    if y["status"] != "done":
        return dict(old=str(x["observed"]), new=y["status"], slot=None)
    bad = next((s for s, v in x["observed"].items() if s not in y["observed"] or not refines(v, y["observed"][s])), None)
    return None if bad is None else dict(slot=bad[1], old=x["observed"][bad], new=y["observed"].get(bad))


def poison_witness(old, new, inputs, names, semantics, prefer, limit=2000):
    """A difference that needs a poison input, or None. The witness does not list this input.

    `names` has the inputs that can be poison. One input is poison at a time, and the others have some simple values. The
    inputs come first that a changed operation reads.
    """
    at = {x["location"]: 1 << bits(x["type"]) for x in inputs}
    simple = [lambda k: 0, lambda k: 1, lambda k: 2, lambda k: -1, lambda k: 2 * k + 3]
    for i in related_inputs(inputs, (old, new), count=4):
        name = inputs[i]["location"]
        for value in simple if name in names else ():
            row = {x: value(k) % size for k, (x, size) in enumerate(at.items()) if x != name}
            x, y = (run(g, {**row, name: POISON}, semantics, limit=limit) for g in (old, new))
            found = difference(x, y)
            if found and (prefer is None or prefer(row)):
                return dict(found, inputs=row)
    return None


def differential(old, new, contract, semantics, count, *, keep=8, limit=20000, boundary=False, prefer=None, poison=()):
    """Run both graphs on one input set. Return witness, banks and counts.

    The witness is the first difference for which `prefer(inputs)` is true, or else the first difference.

    Straight code also gets the boundary rows. Other code gets them if `boundary` is set.

    A bank gives each value one entry for each kept row, in one order for both sides. The entry is None
    if the value has no definition on this row, so use `common` to compare two values.

    `poison` names inputs that can be poison. They are tried last, so a witness with defined inputs always wins.

    `stalled` lists the rows on which exactly one side used all its steps.
    Such a row is no witness. It only says where to look for a cycle.
    """
    inputs = contract["entry"]["inputs"]
    rows = sample_rows(inputs, count)
    line = straight(old) and straight(new)
    if line or boundary:
        # After the corner rows, which give the simplest witness. The last rows fill the banks.
        at = len(rows) - count
        rows[at:at] = boundary_rows(inputs, (old, new), semantics)
    # An adapter can have inputs that do not take each value, for example the address of an object.
    place = getattr(semantics, "place", None) or (lambda row: row)
    rows = [place(row) for row in rows]
    result = dict(status="done", inputs=len(rows), completed=0, witness=None, stalled=[], banks=[])
    if line:
        a, left, u = sweep(old, rows, semantics, keep)
        b, right, v = sweep(new, rows, semantics, keep)
        outcomes = [tuple(dict(status="undefined" if bad else "done", observed=seen) for seen, bad in pair)
                    for pair in zip(zip(a, u), zip(b, v))]
        result["banks"] = [dict(source="data", old=left, new=right)]
    else:
        outcomes = []
        left, right = {}, {}
        spent = 0
        for k, row in enumerate(rows):
            traces = ({}, {}) if k >= len(rows) - keep else (None, None)
            # Bound the whole run. A loop can use every step on each row.
            bound = min(limit, max(2000, 600000 - spent))
            x = run(old, row, semantics, limit=bound, record=traces[0])
            y = run(new, row, semantics, limit=bound, record=traces[1])
            spent += x["steps"] + y["steps"]
            outcomes.append((x, y))
            if traces[0] is not None and x["status"] == y["status"] == "done":
                for bank, trace in ((left, traces[0]), (right, traces[1])):
                    for name, values in trace.items():
                        bank.setdefault(name, {})[k] = tuple(values[:4])
        # Large loop counts never finish. Small inputs replace those rows.
        rng, short = random.Random(2), count - sum("done" == x["status"] and y["status"] != "limit" for x, y in outcomes)
        for _ in range(4 * count):
            if short <= 0:
                break
            row = place({i["location"]: rng.randrange(min(64, 1 << bits(i["type"]))) for i in inputs})
            x, y = (run(g, row, semantics, limit=min(limit, 2000)) for g in (old, new))
            rows.append(row)
            outcomes.append((x, y))
            short -= x["status"] == "done" and y["status"] != "limit"
        result["inputs"] = len(rows)
        kept = sorted({k for bank in (left, right) for t in bank.values() for k in t})
        both = [{n: tuple(map(t.get, kept)) for n, t in bank.items()} for bank in (left, right)]
        if any(both):
            result["banks"] = [dict(source="data", old=both[0], new=both[1])]
    first = None
    for row, (x, y) in zip(rows, outcomes, strict=True):
        if (x["status"], y["status"]) in (("done", "limit"), ("limit", "done"), ("limit", "undefined")):
            result["stalled"].append((row, x, y))
        result["completed"] += x["status"] == "done" and y["status"] != "limit"
        if found := difference(x, y):
            found = dict(found, inputs=row)
            if prefer is None or prefer(row):
                result["witness"] = found
                break
            first = first or found
    result["witness"] = result["witness"] or first
    if poison and not result["witness"]:
        result["witness"] = poison_witness(old, new, inputs, set(poison), semantics, prefer)
    return result


def check_statement(dag, semantics, *, count=64, extra=(), seed=1):
    """Search a local statement for a concrete counterexample.

    A trap is undefined behavior of its side, also if no output shows the result. If the source traps, the
    target can do anything. If only the target traps, the row is a counterexample, and `output` is None.
    """
    widths = [bits(t) for t in dag["inputs"]]
    if None in widths:
        raise Unsupported("statement input type")
    rng = random.Random(seed)
    rows = [list(r) for r in extra]
    corners = [[0, 1 % (1 << w), (1 << w) - 1, 1 << (w - 1), POISON] for w in widths]
    for k in range(5):
        rows.append([c[k] for c in corners])
    for i in range(len(widths)):
        for k in range(5):
            rows.append([c[k] if j == i else rng.getrandbits(w) for j, (c, w) in enumerate(zip(corners, widths))])
    literals = {int(r[2], 16) for *_, args in dag["nodes"] for r in args if r[0] == "lit"}
    for x in sorted(literals)[:16]:
        for d in (-1, 0, 1):
            rows.append([(x + d) % (1 << w) for w in widths])
            rows.append([~(x + d) % (1 << w) for w in widths])
    rows += [[rng.getrandbits(w) for w in widths] for _ in range(count)]
    functions = [semantics.function(op, tuple(flags), tuple(ref_type(dag, r) for r in args), tuple(types))
                 for op, flags, types, args in dag["nodes"]]
    traps, sides = trap_test(semantics), [set(postorder(dag, s)) for s in (0, 1)]
    kinds = [tuple(ref_type(dag, r) for r in args) for *_, args in dag["nodes"]]
    for row in rows:
        values, undefined = [], [False, False]

        def read(r):
            return row[r[1]] if r[0] == "in" else int(r[2], 16) if r[0] == "lit" else values[r[1]][r[2]]
        for k, (f, (op, *_, args)) in enumerate(zip(functions, dag["nodes"])):
            xs = [read(r) for r in args]
            if traps(op, kinds[k], xs):
                undefined = [bad or k in side for bad, side in zip(undefined, sides)]
            values.append(f(*xs))
        if undefined[0]:
            continue
        if undefined[1]:
            return dict(inputs=list(row), output=None, old="defined", new="undefined")
        for k, (a, b) in enumerate(dag["outputs"]):
            x, y = read(a), read(b)
            if not refines(x, y):
                return dict(inputs=list(row), output=k, old=x, new=y)
    return None


def ref_type(dag, r):
    if r[0] == "in":
        return dag["inputs"][r[1]]
    return r[1] if r[0] == "lit" else dag["nodes"][r[1]][2][r[2]]
