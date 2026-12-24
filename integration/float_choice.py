"""Search for the results that a proof selects for the fast-math flags of the old side (Phase 2.9, C2). Untrusted.

A flag of the old side is a choice (float_flags.py). A proof can select one result of each choice before it compares the two
functions. `candidates` proposes selections, the most similar function first. The kernel checks the selected program and the proof
about it (`FPProgram.Refines.chosen` in GMIR/FPFlagRules.lean).
"""
from collections import Counter
import itertools

from float_format import FORMATS
from region_compose import literal, reads
from region_float import MARKS, choose, is_fp, shape
from region_program import target

PICKS = 6       # All selections of so many picks. With more picks, one pick changes at a time.
SIGNS = 2       # The zeros for which `candidates` tries both signs.
TRIES = 3       # The selections of the picks that the composer sees.


def is_pick(inst):
    return inst[:2] == ("pick", 1)


def unknown_picks(insts):
    """The choices between a rewrite without a rule and another value: the pick -> its rewrite."""
    made = {target(i): i for i in insts}
    found = {}
    for i in insts:
        if type(i[0]) is int and i[2][:2] == ("op", "G_SELECT"):
            pick, other, *_ = (made.get(x) for x in reads(i))
            if pick and is_pick(pick) and other and other[0] == "rewrite":
                found[pick] = other
    return found


def live(blocks, merge=False):
    """The registers that the end of the function can need, with a known condition of each G_SELECT, and the shape of each
    floating-point operation. With `merge`, a G_SELECT between one register and itself does not need its condition."""
    known, needs, sites, todo = {}, {}, {}, []
    for insts, term in blocks:
        for inst in insts:
            key, value, some = target(inst), literal(inst), list(reads(inst))
            known.pop(key, None)
            if value is not None:
                known[key] = value
            if type(inst[0]) is int and inst[2][:2] == ("op", "G_SELECT") and all(x[0] == "in" for x in inst[2][3]):
                condition, first, second = [(x[2], x[1]) for x in inst[2][3]]
                if condition in known:
                    some = [first if known[condition] % 2 else second]
                elif merge and first == second:
                    some = [first]
            needs.setdefault(key, set()).update(some)
            if is_fp(inst) and inst[0] not in (*MARKS, "rewrite"):
                sites[key] = shape(inst)
        jumps = [term[2]] if term[0] == "br" else [term[3], term[5]] if term[0] == "brcond" else []
        todo += term[2] if term[0] == "ret" else [(1, term[1])] if term[0] == "brcond" else []
        for phis in jumps:
            for phi in phis:
                needs.setdefault(target(phi), set()).update(reads(phi))
    todo, seen = [tuple(r) for r in todo], set()
    while todo:
        key = todo.pop()
        if key not in seen:
            seen.add(key)
            todo += needs.get(key, ())
    return seen, sites


def profile(blocks):
    """The floating-point operations that the end of the function can need."""
    seen, sites = live(blocks)
    return Counter(sites[k] for k in seen if k in sites)


def distance(a, b):
    return sum(((a - b) + (b - a)).values())


def zeros(blocks):
    """(some, constants). `some` has the zero that the user of a flipped constant needs: the register -> (constant, zero). The neutral
    constant of G_FADD is -0. `constants` has each flipped constant."""
    known, flips, found, constants = {}, {}, {}, {}
    for insts, _ in blocks:
        for inst in insts:
            key, value = target(inst), literal(inst)
            if value is not None:
                known[key] = value
            if inst[0] == "flip" and (operand := known.get(reads(inst)[0])) is not None:
                constants[key] = operand
                if operand % (1 << key[0] - 1) == 0:
                    flips[key] = operand
            if inst[0] == "arith":
                for at, r in enumerate(reads(inst)):
                    want = FORMATS[inst[2]].signbit if inst[1] == "add" else 0 if (inst[1], at) == ("sub", 1) else None
                    if r in flips and want is not None and want != flips[r]:
                        found[r] = flips[r], want
    return found, constants


def candidates(old, new):
    """(selection, zeros) for the composer. The selection is None if the old side has no choice of a flag."""
    where = [(b, k, i) for b, (insts, _) in enumerate(old.blocks) for k, i in enumerate(insts)]
    # A rewrite without a rule is a result only if the new side has the same expression.
    wanted = Counter(shape(i) for insts, _ in new.blocks for i in insts if i[0] == "rewrite")
    fixed, kept = {}, {}
    for b, (insts, _) in enumerate(old.blocks):
        unknown = unknown_picks(insts)
        for k, i in enumerate(insts):
            if is_pick(i) and i in unknown:
                text = shape(unknown[i])
                (kept if wanted[text] > 0 else fixed)[b, k] = 0
                wanted[text] -= 1
    picks = [(b, k) for b, k, i in where if is_pick(i) and (b, k) not in fixed and (b, k) not in kept]
    marks = [(b, k) for b, k, i in where if i[0] in MARKS]
    if not marks:
        return [(None, {})]
    present = [i for insts, _ in new.blocks for i in insts if not (is_pick(i) and i in unknown_picks(insts))]

    def selection(chosen):
        chosen = {**fixed, **chosen}
        return [[chosen.get((b, k)) for k in range(len(insts))] for b, (insts, _) in enumerate(old.blocks)]
    found = []
    if not picks or any(map(is_pick, present)):
        found.append({})
        if kept:
            found.append(kept)
    if picks:
        goal = profile(new.blocks)

        def score(row):
            chosen = {**fixed, **dict(zip(picks, row))}
            blocks = [([choose(i, chosen.get((b, k))) for k, i in enumerate(insts)], term) for b, (insts, term) in enumerate(old.blocks)]
            return distance(profile(blocks), goal), sum(row)
        if len(picks) <= PICKS:
            rows = sorted(itertools.product((0, 1), repeat=len(picks)), key=score)[:TRIES]
        else:
            row, best = [0] * len(picks), None
            while best is None or score(row) < best:
                best = score(row)
                row = min((row, *([*row[:k], 1 - row[k], *row[k + 1:]] for k in range(len(row)))), key=score)
            rows = [row, [0] * len(picks)]
        found += [dict(zip(picks, row)) for row in rows]
        if kept:
            found += [{**kept, **dict(zip(picks, row))} for row in rows]
    # A flip of a constant can give the other zero. If the new side has a flip too, the two can be one step.
    some, constants = zeros(old.blocks)
    order = [some, {}] if some and not any(i[0] == "flip" for i in present) else [{}, some] if some else [{}]
    # Then each constant has a sign that the proof selects, so that an operation on constants has one result.
    free = [r for r, c in constants.items() if c % (1 << r[0] - 1) == 0][:SIGNS]
    more = [{r: (c, c ^ (1 << r[0] - 1) if r in other else c) for r, c in constants.items()} for n in range(len(free) + 1)
              for other in itertools.combinations(free, n)] if constants else []
    return [(selection(chosen), given) for some in (order, more) for chosen in found for given in some]
