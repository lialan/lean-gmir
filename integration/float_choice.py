"""Search for the results that a proof selects for the fast-math flags of the old side (Phase 2.9, C2). Untrusted.

A flag of the old side is a choice (float_flags.py). A proof can select one result of each choice before it compares the two
functions. `candidates` uses the def-use graph of the target to select an arm. The kernel checks the selected program and the proof
about it (`FPProgram.Refines.chosen` in GMIR/FPFlagRules.lean).
"""

from float_format import FORMATS
from region_compose import literal, reads
from region_float import MARKS, is_fp, shape
from region_program import target


def is_pick(inst):
    return inst[:2] == ("pick", 1)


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
    """Use the rewrite arm when it produces a required operation, else the original.

    An unmatched rewrite has no semantics to use in a proof. A matched pair
    can keep the pick and relate both arms. Each selection needs Refines.chosen.
    """
    if not any(i[0] in MARKS for body, _ in old.blocks for i in body):
        return [(None, {})]
    seen, sites = live(new.blocks)
    wanted = {op for k, op in sites.items() if k in seen}
    rewrites = {shape(i) for body, _ in new.blocks for i in body if i[0] == "rewrite"}
    chosen, paired = [], []
    for body, _ in old.blocks:
        made = {target(i): i for i in body}

        def producer(key):
            inst = made.get(key)
            while inst and inst[0] in MARKS:
                inst = made.get(reads(inst)[0])
            return inst

        arms = {}
        for inst in body:
            if is_fp(inst) or type(inst[0]) is str or inst[2][:2] != ("op", "G_SELECT") or len(reads(inst)) != 3:
                continue
            cond, yes, no = reads(inst)
            pick, form = made.get(cond), producer(yes)
            if pick and is_pick(pick) and form:
                if form[0] == "rewrite" and shape(form) in rewrites:
                    continue
                arms[cond] = int(is_fp(form) and shape(form) in wanted)
        chosen.append([arms.get(target(i)) if is_pick(i) else None for i in body])
        paired.append([None] * len(body))
    neutral, constants = zeros(old.blocks)
    signs = {k: neutral.get(k, (v, v)) for k, v in constants.items()}
    # Dropping rewrite permissions retains the original expression. Keep
    # shared unknown rewrites paired, and take the ordinary arm elsewhere.
    ordinary = [[None if bit is None else 0 for bit in row] for row in chosen]
    found = [(chosen, neutral)]
    if ordinary != chosen:
        found.append((ordinary, neutral))
    if signs != neutral:
        found.append((chosen, signs))
    if chosen != paired or neutral:
        found.append((paired, {}))
    return found
