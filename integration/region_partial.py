"""Operations that LLVM defines on a range of operands only (Phase 2.7, B2 and B3).

Two operations of the program model have operands without a result, and the pin does not say what
such an execution does:

* `G_UBFX` and `G_SBFX` with an offset or a size from a register. GenericOpcode.md gives the range
  `0 <= lsb < lsb + width <= source bitwidth` and no result outside it.
* `G_SMULFIX` and `G_UMULFIX` if the product does not fit. LangRef.md calls it undefined behavior, but
  Intrinsics.td marks the intrinsic as speculatable, so it is not immediate undefined behavior.

The Lean model gives poison there. The other reading is immediate undefined behavior. This module
permits a function verdict only if both readings agree. It never adds a verdict.

* PROVED (`check_step`). In each step of the composition, each such operation of the new side has the
  operands of one on the old side. If the old one has a result, its operands are defined, so the new
  one reads the same values and has a result too. Thus the new side has no undefined behavior that
  the old side does not have, and the theorem holds for both readings.
* REFUTED (`check_run`). On the input of the counterexample, each such operation that the old side
  executes has a result. Then both readings give the old side the same behavior. The new side ends
  differently in the poison reading. In the other reading it does the same or has undefined behavior,
  and both are wrong. For a bit field the new side must also stay in the range: LLVM's
  `canCreateUndefOrPoison` says that a field creates no poison, so a third reading exists there.
"""
import fixed_point
import region_traps
from region_core.exec import POISON

FIELDS = ("G_UBFX", "G_SBFX")


def is_field(expr):
    """A field with an operand from a register. The model rejects two literals outside the range."""
    return expr[0] == "op" and expr[1] in FIELDS and any(a[0] != "lit" for a in expr[3][1:])


def is_fixed(expr):
    form = fixed_point.parse(expr[1]) if expr[0] == "op" else None
    return form is not None and not form[2]


def partial(expr):
    return is_field(expr) or is_fixed(expr)


def needs_check(*programs):
    return any(partial(i[2]) for p in programs for insts, _ in p.blocks for i in insts)


def condition(w, expr, args):
    """The question that decides if the operation has a result, over interned operands."""
    if not partial(expr):
        return None
    if is_field(expr):
        return "range", w, args[1], args[2]
    signed, div, _, scale, edge = fixed_point.parse(expr[1])
    # The direction counts for the question only if the result is not exact.
    up = () if fixed_point.exact(expr[1]) else (args[2],)
    return "fits", w, signed, div, scale, edge, *(args[:2] if div else sorted(args[:2])), *up


def check_step(kind, lists, step):
    """Raise `LookupError` if the new side of this step can lack a result where the old side has one."""
    if kind in ("same", "step") or not any(partial(i[2]) for i in lists["new"]):
        return
    if kind == "newOnly":
        raise LookupError("only the new side has an operation without a result for some operands")
    terms = region_traps.Terms()
    old = region_traps.of_instructions(terms, lists["old"], [(w, a) for w, a, _ in step["ins"]],
                                       step["oldConst"], condition)
    new = region_traps.of_instructions(terms, lists["new"], [(w, b) for w, _, b in step["ins"]],
                                       step["newConst"], condition)
    if missing := set(new) - set(old):
        raise LookupError(f"{len(missing)} operations of the new side can lack a result where the old side has one")


def has_result(expr, values):
    """The operation has a result on these operands. A poison operand can be each value, so the answer is no."""
    if is_field(expr):
        at, size = values[1:]
        return POISON not in (at, size) and 0 < size <= expr[2] - at
    return POISON not in values and fixed_point.value(expr[1], expr[2], *values) is not None


def check_runs(sides, entry):
    """The condition of a refutation: raise `LookupError` if the readings can differ on this entry state."""
    check_run(sides["old"], entry, fixed=True)
    check_run(sides["new"], entry, fixed=False)


def check_run(program, entry, *, fixed, limit=100000):
    """Run one side on one entry state. Raise `LookupError` if an operation of `partial` has no result.

    `fixed` says if this also counts for the fixed-point operations. `entry` maps (width, number) to a value.
    """
    from region_choice import evaluate, jump, read
    at, regs, seen = 0, dict(entry), set()
    for _ in range(limit):
        state = at, frozenset(regs.items())
        if state in seen:
            return  # The run repeats a state, so it has no other operands.
        seen.add(state)
        insts, term = program.blocks[at]
        for inst in insts:
            expr = inst[2]
            if (is_field(expr) or fixed and is_fixed(expr)) and not has_result(
                    expr, [read(regs, a) for a in expr[3]]):
                raise LookupError("the counterexample depends on an operation without a result")
            value = evaluate(inst, regs)
            if value is None:
                return  # A trap ends the run.
            regs = {**regs, (inst[0], inst[1]): value}
        result = jump(term, regs)
        if result[0] != "next":
            return
        _, at, regs = result
    raise LookupError("the run of the counterexample is too long to examine its operands")
