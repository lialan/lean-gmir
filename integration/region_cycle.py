"""Find evidence that a run repeats without end. Untrusted search.

A run that uses all its steps shows nothing. This search looks for a cycle in
such a run: two visits to one block with the same values in the registers that
control the blocks between them. Other registers, such as an accumulator, may
differ. `GMIR/Refute.lean` defines the check (`Program.cycles`) and proves that
it gives divergence. The kernel evaluates it, so a wrong proposal here is
rejected there.
"""
from region_compose import reads
from region_core.exec import POISON, run
from region_partial import partial
from region_program import LOCATIONS, Program, Unsupported, can_trap, location, stop

ROWS = 4  # Entry states to examine for one function.
SPAN = 64  # Visits to the header within one cycle.
LIMIT = 2000


def may_trap(inst):
    """In one of the readings of GMIR/Reading.lean."""
    return can_trap(inst) or partial(inst[2])


def control_slice(blocks, visited):
    """The registers that decide traps and branches in the visited blocks, closed under reads."""
    insts, keep = [], set()
    for b in visited:
        body, term = blocks[b]
        insts += body
        if term[0] == "br":
            insts += term[2]
        elif term[0] == "brcond":
            keep.add((1, term[1]))
            insts += [*term[3], *term[5]]
    for inst in insts:
        if may_trap(inst):
            keep.update(reads(inst))
    changed = True
    while changed:
        changed = False
        for inst in insts:
            if (inst[0], inst[1]) in keep and not keep.issuperset(reads(inst)):
                keep.update(reads(inst))
                changed = True
    return sorted(keep)


def find(graph, inputs, semantics, limit=LIMIT):
    """Return the ending `diverges` for one entry state, or None."""
    try:
        program = Program(graph.doc)
    except Unsupported:
        return None
    defs = {number: name for name, number in program.names.items()}
    places = {location(name): name for name in {*graph.locations, *inputs}}
    trace = []
    result = run(graph, inputs, semantics, limit=limit,
                 visit=lambda block, env, state: trace.append((block, dict(env), dict(state))))
    if result["status"] != "limit" or not trace:
        return None

    def value(at, number):
        _, env, state = trace[at]
        return state.get(places.get(number), POISON) if number >= LOCATIONS else env.get(defs.get(number), POISON)

    def match(i, j):
        keep = control_slice(program.blocks, sorted({b for b, *_ in trace[i:j]}))
        return keep if all(value(i, r) == value(j, r) for _, r in keep) else None

    # The last step of the trace can be a partial block, so the cycle ends at an earlier visit.
    header = trace[-1][0]
    visits = [k for k, (b, *_) in enumerate(trace) if b == header]
    for span in range(1, min(SPAN, len(visits) - 1) + 1):
        if match(visits[-1 - span], visits[-1]) is None:
            continue
        for i, j in zip(visits, visits[span:]):
            keep = match(i, j)
            if keep is not None:
                return dict(kind="diverges", lead=i, period=j - i, keep=[list(x) for x in keep])
    return None


def witness(graphs, stalled, semantics):
    """One entry state on which one side repeats without end and the other side does not.

    `stalled` lists `(inputs, old result, new result)` where exactly one side
    used all its steps.
    """
    rows = sorted(stalled, key=lambda row: (sum(row[0].values()), sorted(row[0].items())))
    for inputs, *results in rows[:ROWS]:
        ends = {}
        for side, graph, result in zip(("old", "new"), graphs, results):
            end = find(graph, inputs, semantics) if result["status"] == "limit" else \
                stop("returns" if result["status"] == "done" else "undefined")
            if end is None:
                break
            ends[side] = end
        else:
            return dict(inputs=inputs, slot=None, old=ends["old"]["kind"], new=ends["new"]["kind"], ends=ends)
    return None
