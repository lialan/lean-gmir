"""Comparisons and the select operation."""
from family import Family, Immediate, Operation, POISON, node, signed

PREDICATES = {
    "eq": lambda a, b, w: a == b, "ne": lambda a, b, w: a != b,
    "slt": lambda a, b, w: signed(a, w) < signed(b, w), "sgt": lambda a, b, w: signed(a, w) > signed(b, w),
    "ugt": lambda a, b, w: a > b, "ult": lambda a, b, w: a < b,
    "sge": lambda a, b, w: signed(a, w) >= signed(b, w), "sle": lambda a, b, w: signed(a, w) <= signed(b, w),
    "uge": lambda a, b, w: a >= b, "ule": lambda a, b, w: a <= b,
}


def equal_operands(outs, ins, extra):
    return ins[0] == ins[1]


def compare(shape):
    """The flag `samesign` makes the result poison if the operands have different signs (LangRef.md, `icmp`)."""
    holds, w, samesign = PREDICATES[shape.extra], shape.ins[0], "samesign" in shape.flags
    return lambda a, b: None if samesign and (a ^ b) >> (w - 1) else int(holds(a, b, w))


def three_way(less):
    def run(shape):
        f, w = PREDICATES[less], shape.ins[0]
        return lambda a, b: f(b, a, w) - f(a, b, w)
    return run


def select(shape):
    """Poison propagates from the condition and from the arm that it takes, and not from the other arm."""
    return lambda c, a, b: POISON if c == POISON else a if c else b


def same_sign(x):
    return node("G_ICMP:sge", 1, node("G_XOR", x.iw, x.a, x.b), x.zero)


FAMILY = Family(
    name="compare",
    operations=(
        # A result of more than one bit is the zero extension of this one (truths.py).
        Operation("G_ICMP", 2, equal_operands, ".cmp .{extra} {0} {1}", compare, True, defined=True,
                  flags=dict(samesign=same_sign),
                  immediate=Immediate("first", r"intpred\((\w+)\)", r"\w+", tuple(PREDICATES), "intpred({})"),
                  limits=lambda outs, ins, extra, args: outs[0] == 1),
        *(Operation(name, 2, equal_operands, lean, three_way(less), False, defined=True,
                    limits=lambda outs, ins, extra, args: outs[0] >= 2)
          for name, lean, less in (("G_UCMP", ".cmp3 false {0} {1}", "ult"), ("G_SCMP", ".cmp3 true {0} {1}", "slt"))),
        # LangRef.md: `unpredictable` says that the choice of the select "is completely unpredictable". It is about speed only.
        Operation("G_SELECT", 3, lambda outs, ins, extra: ins[1] == ins[2] == outs[0], ".select {0} {1} {2}", select, True,
                  defined=True, raw=True, transparent=True, formats=True, hints=("unpredictable",), limits=lambda outs, ins, extra, args: ins[0] == 1),
    ),
    tests=("test_control", "test_region_alignment"),
    document="docs/families/compare.md",
    lemmas=("GMIR/Compare.lean", "GMIR/GuardedSelect.lean"),
)
