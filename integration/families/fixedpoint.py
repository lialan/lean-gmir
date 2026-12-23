"""The eight generic fixed-point operations. integration/fixed_point.py has the keys, the values and the traps.

In a program, an operation has the rounding direction of the execution as a third operand (`Operation.rounding`). A
multiplication with the scale 0 is exact, so only this form is an operation of the table.
"""
import fixed_point
from family import POISON, Family, Immediate, Operation, Strategy, same


def operation(name):
    exact = fixed_point.exact(name + ":0")

    def rounding(extra, w):
        key = f"{name}:{extra}"
        if not fixed_point.parse(key) or not fixed_point.legal(key, w):
            return "fixed-point-scale"
        return None if fixed_point.exact(key) else "nondeterministic-value"

    def run(shape):
        key, w = f"{name}:{shape.extra}", shape.outs[0]
        return lambda *xs: fixed_point.value(key, w, *xs)

    def traps(w, values, extra):
        return fixed_point.traps(f"{name}:{extra}", w, *(None if v == POISON else v for v in values))

    return Operation(
        name, 2, same, lambda texts, args, extra, slot: fixed_point.lean(f"{name}:{extra}", texts), run, exact,
        # `:edge` is only in a program: the second reading of a result that fits on one side.
        immediate=Immediate("last", f"({fixed_point.SCALE})", f"(?:{fixed_point.SCALE})(?::edge)?", ("0",) if exact else ()),
        rounding=rounding, traps=None if exact else traps, planned=False)


def range_candidate(dag, layout):
    """The folds of GMIR/RangeFolds.lean. Each input adds a poison case."""
    from mir import is_partial     # mir.py reads the families.
    return (not (layout and "scalable" in layout) and dag["guard"] == ["true"] and 1 <= len(dag["inputs"]) <= 4
            and any(is_partial(op, args) or op in ("G_SMULFIXSAT:0", "G_UMULFIXSAT:0")
                    for op, _, args in dag["nodes"]))


def range_theorem(dag):
    cases = " <;> ".join(f"cases e.read {w} {i}" for i, w in enumerate(dag["inputs"]))
    return f"""
set_option linter.all false in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Op.eval, Pieces.eval]
    {cases}
  all_goals rangeFold
"""


FAMILY = Family(
    name="fixedpoint",
    operations=tuple(map(operation, fixed_point.NAMES)),
    strategies=(Strategy("ranges", 30, range_candidate, range_theorem),),
    tests=("test_fixed_point", "test_readings"),
    document="docs/families/fixedpoint.md",
    lemmas=("GMIR/FixedPoint.lean", "GMIR/RangeFolds.lean", "GMIR/Reading.lean", "GMIR/ChoiceReading.lean",
            "GMIR/Interval.lean", "GMIR/InRange.lean"),
)
