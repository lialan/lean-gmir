"""Concrete integer semantics for the untrusted executor. The families have the arithmetic (`Operation.run`).

Tests compare each operation with the Lean evaluator on random samples.
Poison propagates through every operand except the arm that a select skips.
"""
from functools import cache
import re

import families
from family import Shape
import float_ops
from mir import FLAGS, Invalid
from region_graph import check_operands, results
import region_pointer
from region_core.exec import POISON, Unsupported


@cache
def function(op, flags, ins, outs):
    """Compile one operation to a Python function that returns a tuple."""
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
    decl, extra = families.split(op)
    return bool(decl and decl.traps and decl.traps(int(types[1][1:]), values, extra))


def limit(op, outs):
    """The operand that has a limit, and the limit. A shift by the width of the value or more is poison."""
    decl, _ = families.split(op)
    return (decl.limit, int(outs[0][1:])) if decl and decl.limit is not None and re.fullmatch("i[1-9][0-9]*", outs[0]) else None


class Semantics:
    function = staticmethod(function)
    limit = staticmethod(limit)
    place = staticmethod(region_pointer.place)
    corners = staticmethod(float_ops.corners)
    traps = staticmethod(traps)
