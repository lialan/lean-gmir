"""Operations that LLVM defines on a range of operands only (Phase 2.7, B2 and B3).

Some operations of the program model have operands without a result, and the pin does not say what
such an execution does:

* `G_UBFX` and `G_SBFX` with an offset or a size from a register. GenericOpcode.md gives the range
  `0 <= lsb < lsb + width <= source bitwidth` and no result outside it.
* `G_SMULFIX` and `G_UMULFIX` if the product does not fit, `G_SDIVFIX` and `G_UDIVFIX` if the quotient does not
  fit. LangRef.md calls it undefined behavior.
* `TRUTH`, a condition or a carry of more than one bit (integration/families/truths.py), if it is not 0 or 1.

So a claim about a function with such an operation also says that no execution leaves the range:

* PROVED: `RefinesInRange` of GMIR/InRange.lean. The contract holds in each reading of a poison operand
  (`RefinesInEach`), and both programs are `InRange`. `integration/region_ranges.py` finds the bounds. Without them
  there is no verdict. In a changed region, each such operation of the new side also needs the condition of one on
  the old side. `matches` names the pairs, and Lean compares the expressions (`EachSim.region`).
* REFUTED: `RefutedInRange`. The contract holds in no reading, and in the counterexample each such operation that
  BOTH sides execute has defined operands in the range. So no unspecified result takes part in it.

This module only finds the evidence that the kernel checks, and it names the reason if there is none.

A claim of the total conclusion has no proof if a side has such an operation. No fact of the rank certificate shows
that its operands are in the range.
"""
import fixed_point
import region_ranges
from region_core.exec import POISON

FIELDS = region_ranges.FIELDS
REASON = "unspecified-result: "


def is_field(expr):
    """A field with an operand from a register. The model rejects two literals outside the range."""
    return expr[0] == "op" and expr[1] in FIELDS and any(a[0] != "lit" for a in expr[3][1:])


def is_product(expr):
    form = fixed_point.parse(expr[1]) if expr[0] == "op" else None
    return form is not None and not form[1] and not form[2]


def partial(expr):
    """`Expr.needs` of GMIR/Reading.lean is not `none`."""
    return is_field(expr) or is_product(expr)


def limited(expr):
    """The claim needs the range of this operation: a field from registers, a product or quotient without saturation, or a
    truth value of more than one bit."""
    return is_field(expr) or region_ranges.ranged(expr) in ("fix", "truth")


def has_range(key):
    """The operation of a graph can have a condition in `matches`."""
    op = key.split(" ")[0]
    form = fixed_point.parse(op)
    return op in FIELDS or form is not None and not form[1] and not form[2]


def on_edge(expr):
    """`Expr.edgeFree` of GMIR/ChoiceReading.lean is false: a result that fits on one side only has two readings.

    Only a program with choices has such an operation.
    """
    form = fixed_point.parse(expr[1]) if expr[0] == "op" else None
    return form is not None and not form[2] and not fixed_point.exact(expr[1])


def at_edge(inst):
    """`Inst.atEdge true`: the other answer for one instruction."""
    w, dst, expr = inst
    return (w, dst, (expr[0], fixed_point.at_edge(expr[1]), *expr[2:])) if on_edge(expr) else inst


def is_site(inst):
    return type(inst[0]) is str


def settled(lists):
    """The conditions of `EachChoices.plain`, without a division on the new side that has no result."""
    return all(is_site(i) or not on_edge(i[2]) and not (side == "new" and partial(i[2]))
               for side, insts in lists.items() for i in insts)


def needs_check(*programs):
    """One of the programs has an operation with a range."""
    return any(not is_site(i) and limited(i[2]) for p in programs for insts, _ in p.blocks for i in insts)


def range_proof(program, target):
    """The Lean arguments of `rangesOK` for one program. Raise `LookupError` with the reason if there is no proof."""
    try:
        return region_ranges.lean(region_ranges.certificate(program, target))
    except LookupError as exc:
        raise LookupError(f"no proof that each operand of {exc.args[0]} is in the range that LLVM defines") from exc


def condition(w, expr, args):
    """The condition of `Expr.needs`, over interned operands. The source of a field does not count."""
    if is_field(expr):
        return "field", w, args[1], args[2]
    return ("product", w, expr[1], *args) if is_product(expr) else None


def exchanged(key):
    """`Expr.exchange`: the factors of a product in the other order."""
    return (*key[:3], key[4], key[3], *key[5:]) if key[0] == "product" else key


def matches(kind, lists, step, context=None):
    """The positions `ks` of `EachSim.region`, or None if the step needs no pairs.

    `context` has the instructions that define old registers, for a region with facts (`EachSimUnder.context`).

    Raise `LookupError` if the new side of this step can lack a result where the old side has one.
    """
    import region_traps     # It reads the statements, and this module is a part of them.
    if kind in ("same", "step") or not any(partial(i[2]) for i in lists["new"]):
        return None
    if kind == "newOnly":
        raise LookupError("only the new side has an operation without a result for some operands")
    terms = region_traps.Terms()
    if context is None:
        old = region_traps.of_instructions(terms, lists["old"], [(w, a) for w, a, _ in step["ins"]],
                                           step["oldConst"], condition)
        new = region_traps.of_instructions(terms, lists["new"], [(w, b) for w, _, b in step["ins"]],
                                           step["newConst"], condition)
    else:
        state = {}
        region_traps.of_instructions(terms, context, [], [], condition, state)
        start = {(w, b): state[w, a] if (w, a) in state else terms.node("free", w, a) for w, a, b in step["ins"]}
        old = region_traps.of_instructions(terms, lists["old"], [], [], condition, state)
        new = region_traps.of_instructions(terms, lists["new"], [], step["newConst"], condition, start)
    known = {}
    for k, key in enumerate(old):
        known.setdefault(key, (k, False))
    for k, key in enumerate(old):
        known.setdefault(exchanged(key), (k, True))
    if missing := set(new) - set(known):
        raise LookupError(f"{len(missing)} operations of the new side can lack a result where the old side has one")
    return [known[key] for key in new]


# The executions of a counterexample. The kernel examines them again (`decides`, `decidedAlong`).


def decided(expr, values):
    """`Expr.decided`: the operands are defined and in the range. A zero divisor is undefined behavior that LLVM states."""
    if is_field(expr):
        at, size = values[1:]
        return POISON not in (at, size) and 0 < size <= expr[2] - at
    if region_ranges.ranged(expr) == "truth":
        return values[0] == POISON or values[0] <= 1
    if region_ranges.ranged(expr) != "fix":
        return True
    form, w = fixed_point.parse(expr[1]), expr[2]
    if POISON in values[:2]:
        return False
    x, y = (fixed_point.number(v, w, form[0]) for v in values[:2])
    return form[1] and y == 0 or region_ranges.fits(form, w, x, y)


def examined(inst, regs, place):
    from region_choice import read
    return is_site(inst) or not limited(inst[2]) or decided(inst[2], [read(regs, a) for a in inst[2][3]])


def follow(program, entry, coins=None, limit=100000, good=examined):
    """Run one side. Say if each operation with a range that runs is decided, or another condition `good` holds.

    `coins` has the choices of one execution of a program with choices. Without it the program has none. Raise
    `LookupError` if the run repeats a state or is too long, because the kernel needs its end.
    """
    from region_choice import jump, run_one
    from region_program import location
    from worker import current_inputs, require
    expected = {location(name): v for name, v in current_inputs().items()}
    require(len(entry) == len(expected) and {r: v for (_, r), v in entry.items()} == expected,
            "wrong execution entry")
    at, regs, seen = 0, dict(entry), set()
    for n in range(limit if coins is None else len(coins)):
        row = [] if coins is None else coins[n]
        insts, term = program.blocks[at]
        if coins is None:
            state = at, frozenset(regs.items())
            if state in seen:
                if good is not examined:
                    return True     # The run has no new operands after this. Only the ranges need an end for the kernel.
                raise LookupError("a side of the counterexample does not end, and it has an operation with a range")
            seen.add(state)
        for k, inst in enumerate(insts):
            if not good(inst, regs, (at, k)):
                return False
            regs = run_one(inst, regs, row[k] if k < len(row) else 0)
            if regs is None:
                return True
        result = jump(term, regs)
        if result[0] != "next":
            return True
        _, at, regs = result
    raise LookupError("the run of the counterexample is too long to examine its operands")


def joined_lanes(program, graph):
    """The places of the instructions that put bits of several vector lanes in one lane (`region_vector_ops.regroup`)."""
    def of_lanes(ins):
        reads = [r.get("def") or r.get("loc") or "" for r in ins["reads"]]
        return ":" in ins["id"] or any("<" in t for t in ins["origin"]["types"]) or any(c in r for r in reads for c in ":~[")
    rows = graph["instrs"]
    return {at for (k, slot), at in program.where.items() if slot == 0 and rows[k]["opKey"] == "G_MERGE_VALUES" and of_lanes(rows[k])}


def require_whole_lanes(program, graph, entry, coins=None):
    """Raise `LookupError` if the new side of a counterexample puts poison and defined lanes in one lane.

    `AMB.BITCAST_PARTIAL_POISON` of docs/phase26/coverage.json: the model makes the complete result poison. LangRef.md has this rule for
    the byte type, and for integers it says only `as if the value had been stored to memory and read back`. A proof can use the
    model, because it gives the new side less. A refutation must not depend on it. On the old side the rule only
    permits more, so a refutation holds with each other rule too.
    """
    from region_choice import read
    places = joined_lanes(program, graph)

    def whole(inst, regs, place):
        poison = [read(regs, a) == POISON for a in inst[2][3]] if place in places else [False]
        return all(poison) or not any(poison)
    if places and not follow(program, entry, coins, good=whole):
        raise LookupError("the counterexample puts poison and defined lanes in one lane, and LLVM does not say what it is then")


def require_decided(program, entry, coins=None):
    """Raise `LookupError` with the reason if a counterexample at this entry state depends on an unspecified result."""
    if needs_check(program) and not follow(program, entry, coins):
        raise LookupError("the counterexample depends on an operation with a poison operand or an operand outside its range")
