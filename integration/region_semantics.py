"""Concrete integer semantics for the untrusted executor. The families have the arithmetic (`Operation.run`).

Poison propagates through every operand except the arm that a select skips.
"""
from functools import cache
import re

import families
from family import Shape
from worker import require_evaluation
from mir import FLAGS, Invalid
from region_graph import check_operands, results
from region_core.execution import POISON, Unsupported


@cache
def function(op, flags, ins, outs):
    """Only operand execution needs an active entry. Type checks stay pure."""
    compiled = compile_operation(op, flags, ins, outs)

    def apply(*xs):
        require_evaluation()
        return compiled(*xs)
    return apply


def compile_operation(op, flags, ins, outs):
    if op == "not":
        return lambda a: (POISON if a == POISON else a ^ 1,)
    if len(outs) != results(op, outs) or any(not re.fullmatch("i[1-9][0-9]*", t) for t in (*ins, *outs)):
        raise Unsupported(op)
    decl, extra = families.split(op)
    if decl is None:
        raise Unsupported(op)
    if decl.rounding and len(ins) == decl.operands + 1:
        # The program model has the rounding direction as an operand.
        out, *widths = [int(t[1:]) for t in (*outs, *ins)] if len(outs) == 1 else [0, 0]
        if flags or widths.pop() != 1 or not decl.types([out], widths, extra) or decl.rounding(extra.partition(":")[0], out) not in (
                None, "nondeterministic-value"):
            raise Unsupported(op)
        value = decl.run(Shape([out], widths, flags, extra))

        def rounded(*xs):
            y = None if POISON in xs else value(*xs)
            return (POISON if y is None else y,)
        return rounded
    try:
        check_operands(op, outs, ins)
    except Invalid as exc:
        raise Unsupported(str(exc)) from exc
    if not families.exact(op) or any(decl.derived or decl.name not in FLAGS.get(f, ()) for f in flags):
        raise Unsupported(op)
    if decl.copy:
        return lambda a: (a,)
    shape = Shape(*([int(t[1:]) for t in ts] for ts in (outs, ins)), flags, extra)
    run, masks = decl.run(shape), [(1 << w) - 1 for w in shape.outs]
    if decl.raw:
        return lambda *xs: (run(*xs),)

    def apply(*xs):
        # A poison operand makes each result poison. `traps` decides the poison operands of a division that traps.
        ys = None if POISON in xs else run(*xs)
        if ys is None:
            return (POISON,) * len(masks)
        return tuple(y & m for y, m in zip(ys if decl.outs else (ys,), masks, strict=True))
    return apply


def traps(op, types, values):
    """Immediate undefined behavior, as `Expr.traps` of GMIR/Program.lean."""
    require_evaluation()
    decl, extra = families.split(op)
    return bool(decl and decl.traps and decl.traps(int(types[1][1:]), values, extra))


class Semantics:
    function = staticmethod(function)
    traps = staticmethod(traps)
