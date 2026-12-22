"""Operations that LLVM defines on a range of operands only (Phase 2.7, B2 and B3).

Two operations of the program model have operands without a result, and the pin does not say what
such an execution does:

* `G_UBFX` and `G_SBFX` with an offset or a size from a register. GenericOpcode.md gives the range
  `0 <= lsb < lsb + width <= source bitwidth` and no result outside it.
* `G_SMULFIX` and `G_UMULFIX` if the product does not fit. LangRef.md calls it undefined behavior, but
  Intrinsics.td marks the intrinsic as speculatable, so it is not immediate undefined behavior.

Each is poison or immediate undefined behavior. GMIR/Reading.lean defines the readings, and the function
theorem of a program with such an operation is about all of them: `Program.RefinesInEach` for a proof and
`¬ Program.RefinesInSome` for a refutation. This module only finds the evidence that the kernel checks.

* PROVED (`matches`). In a changed region, each such operation of the new side has the condition of one on
  the old side. `matches` names the pairs, and Lean compares the expressions (`EachSim.region`).
* REFUTED (`new_ends_by_product`). The kernel runs both sides in each reading. The old side must return or
  diverge in each one, so each such operation that it executes has a result.

A field of the new side must also stay in its range on the input of a counterexample. This demand is not a
part of the theorem. It only withholds a verdict: a third reading, a field with an unspecified defined
value, could give the correct result by chance.

A program with choices has one more question: the result of a fixed-point operation that fits on one side only
(`on_edge`, GMIR/ChoiceReading.lean). Its claims are `ChoiceProgram.RefinesInEach` and `¬ ChoiceProgram.RefinesInSome`.
One execution of the new side refutes the claim for each answer.

A claim of the total conclusion has no verdict if the old side has such an operation. No fact of the rank
certificate shows that its operands are in the range.
"""
import copy

import fixed_point
import region_traps
from region_core.exec import POISON

FIELDS = ("G_UBFX", "G_SBFX")


def is_field(expr):
    """A field with an operand from a register. The model rejects two literals outside the range."""
    return expr[0] == "op" and expr[1] in FIELDS and any(a[0] != "lit" for a in expr[3][1:])


def is_product(expr):
    form = fixed_point.parse(expr[1]) if expr[0] == "op" else None
    return form is not None and not form[1] and not form[2]


def partial(expr):
    """`Expr.needs` of GMIR/Reading.lean is not `none`."""
    return is_field(expr) or is_product(expr)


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
    """`Program.plain` or `ChoiceProgram.plain` is false for one of the programs."""
    return any(not is_site(i) and (partial(i[2]) or on_edge(i[2])) for p in programs for insts, _ in p.blocks for i in insts)


def condition(w, expr, args):
    """The condition of `Expr.needs`, over interned operands. The source of a field does not count."""
    if is_field(expr):
        return "field", w, args[1], args[2]
    return ("product", w, expr[1], *args) if is_product(expr) else None


def exchanged(key):
    """`Expr.exchange`: the factors of a product in the other order."""
    return (*key[:3], key[4], key[3], *key[5:]) if key[0] == "product" else key


def matches(kind, lists, step):
    """The positions `ks` of `EachSim.region`, or None if the step needs no pairs.

    Raise `LookupError` if the new side of this step can lack a result where the old side has one.
    """
    if kind in ("same", "step") or not any(partial(i[2]) for i in lists["new"]):
        return None
    if kind == "newOnly":
        raise LookupError("only the new side has an operation without a result for some operands")
    terms = region_traps.Terms()
    old = region_traps.of_instructions(terms, lists["old"], [(w, a) for w, a, _ in step["ins"]],
                                       step["oldConst"], condition)
    new = region_traps.of_instructions(terms, lists["new"], [(w, b) for w, _, b in step["ins"]],
                                       step["newConst"], condition)
    known = {}
    for k, key in enumerate(old):
        known.setdefault(key, (k, False))
    for k, key in enumerate(old):
        known.setdefault(exchanged(key), (k, True))
    if missing := set(new) - set(known):
        raise LookupError(f"{len(missing)} operations of the new side can lack a result where the old side has one")
    return [known[key] for key in new]


def has_result(expr, values):
    """`fieldRuns` or `FixOp.runs`: the operation has a result, for each value of a poison operand."""
    if is_field(expr):
        at, size = values[1:]
        return POISON not in (at, size) and 0 < size <= expr[2] - at
    return fixed_point.runs(expr[1], expr[2], *(None if v == POISON else v for v in values))


def new_ends_by_product(sides, entry):
    """Examine the entry state of a counterexample. Raise `LookupError` if the readings can differ there.

    The answer says if the new side executes a product without a result. In the reading `product` its run is
    then undefined.
    """
    if missing_result(sides["old"], entry, (is_field, is_product)) or missing_result(sides["new"], entry, (is_field,)):
        raise LookupError("the counterexample depends on an operation without a result")
    return missing_result(sides["new"], entry, (is_product,))


def answers(program):
    """The program for each answer to the question of the edge. Without such an operation there is one program."""
    if not any(not is_site(i) and on_edge(i[2]) for insts, _ in program.blocks for i in insts):
        return [program]
    other = copy.copy(program)
    other.blocks = [([i if is_site(i) else at_edge(i) for i in insts], term) for insts, term in program.blocks]
    return [program, other]


def lacks_result(program, entry, coins, families):
    """`missing_result` for one execution of a program with choices."""
    from region_choice import jump, read, run_one
    at, regs = 0, dict(entry)
    for row in coins:
        insts, term = program.blocks[at]
        for k, inst in enumerate(insts):
            if not is_site(inst) and any(family(inst[2]) for family in families) and \
                    not has_result(inst[2], [read(regs, a) for a in inst[2][3]]):
                return True
            regs = run_one(inst, regs, row[k] if k < len(row) else 0)
            if regs is None:
                return False
        result = jump(term, regs)
        if result[0] != "next":
            return False
        _, at, regs = result
    return False


def require_fields(program, entry, coins):
    """Each field that the execution of a counterexample uses has a result. See the head of this file."""
    if any(lacks_result(p, entry, coins, (is_field,)) for p in answers(program)):
        raise LookupError("the counterexample depends on an operation without a result")


def missing_result(program, entry, families, limit=100000):
    """Run one side in the poison reading. Say if it executes an operation of `families` without a result.

    `entry` maps (width, number) to a value. Raise `LookupError` if the run is too long to examine.
    """
    from region_choice import evaluate, jump, read
    at, regs, seen = 0, dict(entry), set()
    for _ in range(limit):
        state = at, frozenset(regs.items())
        if state in seen:
            return False  # The run repeats a state, so it has no other operands.
        seen.add(state)
        insts, term = program.blocks[at]
        for inst in insts:
            expr = inst[2]
            if any(family(expr) for family in families) and not has_result(expr, [read(regs, a) for a in expr[3]]):
                return True
            value = evaluate(inst, regs)
            if value is None:
                return False  # A trap ends the run.
            regs = {**regs, (inst[0], inst[1]): value}
        result = jump(term, regs)
        if result[0] != "next":
            return False
        _, at, regs = result
    raise LookupError("the run of the counterexample is too long to examine its operands")
