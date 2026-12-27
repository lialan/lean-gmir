"""The order of independent instructions in a composition.

A step of a composition covers one interval of a block on each side. The lanes
of a vector operation are separate instructions, so the regions of two lanes can
be interleaved and no interval has only one of them. `propose` finds an order of
each block in which each region is one interval. The simulation is then proved
for the programs in that order.

The search is untrusted. `arranged` gives the programs of the steps and `codes`
gives the way back to the order that the compiler printed. Lean checks that way
(`Program.Refines.reorder` in GMIR/Reorder.lean, and
`ChoiceProgram.Refines.reorder` in GMIR/ChoiceReorder.lean) and prints the programs of the
claim, so a wrong order is rejected.
"""
from copy import copy

from region_core.canon import require


def check(rows, prog):
    """`rows` lists for each block the positions of its instructions in the order of the steps."""
    require(type(rows) is list and len(rows) == len(prog.blocks), "composition.schedule block count")
    for row, (insts, _) in zip(rows, prog.blocks):
        require(type(row) is list and all(type(k) is int for k in row) and sorted(row) == list(range(len(insts))),
                "composition.schedule is not an order of the block")


def inverse(order):
    """Position of each member of a checked permutation."""
    positions = [0] * len(order)
    for at, k in enumerate(order):
        positions[k] = at
    return positions


def arranged(prog, rows):
    """The same program with the instructions of each block in the order of `rows`."""
    check(rows, prog)
    out = copy(prog)
    place = [inverse(row) for row in rows]
    out.blocks = [([insts[k] for k in row], term) for row, (insts, term) in zip(rows, prog.blocks)]
    out.where = {i: (b, place[b][k]) for i, (b, k) in prog.where.items()}
    return out


def codes(rows):
    """The numbers for `pullInsts`: they take the instructions back to the order of the program."""
    out = []
    for row in rows:
        if row == list(range(len(row))):
            out.append([])
            continue
        # Count still-present positions before each pull. Bit i is cleared
        # when the instruction at position i leaves the row.
        remaining, code = (1 << len(row)) - 1, []
        for pos in inverse(row):
            bit = 1 << pos
            code.append((remaining & (bit - 1)).bit_count())
            remaining ^= bit
        while code and code[-1] == 0:
            code.pop()  # The rest is in order already.
        out.append(code)
    return out


def depends(insts, reads, target):
    """The earlier positions that must stay before each instruction."""
    writer, readers, out = {}, {}, []
    for k, inst in enumerate(insts):
        own = target(inst)
        inputs = tuple(reads(inst))
        before = {writer[key] for key in (*inputs, own) if key in writer}
        before.update(readers.pop(own, ()))
        for key in inputs:
            readers.setdefault(key, set()).add(k)
        writer[own] = k
        out.append(before)
    return out


def propose(old, new, kinds, partner, reads, target):
    """An order for each side as `dict(old=rows, new=rows)`, or None if there is no better one.

    One unit is a pair of context instructions, all instructions of one region in a block, or another
    instruction. The units get one order that respects the dependencies of both sides.
    """
    sides = dict(old=old, new=new)
    unit_of, units = {}, {}
    mate = {i: j for j, i in partner.items() if i is not None}
    for side, prog in sides.items():
        other = sides["new" if side == "old" else "old"]
        for index, (b, k) in prog.where.items():
            role = kinds[side].get(index, ("alone",))
            twin = (mate if side == "old" else partner).get(index) if role[0] == "context" else None
            if role[0] == "region":
                name = ("region", b, role[1])
            elif twin in other.where and other.where[twin][0] == b:
                name = ("pair", b, index if side == "old" else twin)
            else:
                name = ("alone", b, side, index)
            unit_of[side, b, k] = name
            units.setdefault(name, dict(old=[], new=[]))[side].append(k)
    before = {name: set() for name in units}
    for side, prog in sides.items():
        for b, (insts, _) in enumerate(prog.blocks):
            for k, early in enumerate(depends(insts, reads, target)):
                here = unit_of[side, b, k]
                before[here] |= {unit_of[side, b, x] for x in early} - {here}
    rows = dict(old=[], new=[])
    for b in range(len(old.blocks)):
        done, active, order = set(), set(), []
        wanted = [unit_of["old", b, k] for k in range(len(old.blocks[b][0]))]
        wanted += [unit_of["new", b, k] for k in range(len(new.blocks[b][0]))]
        for root in wanted:
            stack = [(root, False)]
            while stack:
                name, ready = stack.pop()
                if ready:
                    active.discard(name)
                    done.add(name)
                    order.append(name)
                elif name not in done:
                    if name in active:
                        return None  # Two units need each other, so no order has both as intervals.
                    active.add(name)
                    stack.append((name, True))
                    todo = [x for x in sorted(before[name], key=str) if x not in done]
                    if any(x in active for x in todo):
                        return None
                    stack += [(x, False) for x in todo]
        for side in rows:
            rows[side].append([k for name in order for k in sorted(units[name][side])])
    if all(row == sorted(row) for side in rows.values() for row in side):
        return None
    return rows
