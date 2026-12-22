"""Sums, differences and products with a second result for the overflow or the carry (M01).

An operation with two results is two instructions of the Lean program, one for each result. Both read the same operands
and stand next to each other, so both values come from one evaluation: `Overflow.eval` or `Carry.eval`. This is correct
because the operations are deterministic.
"""
import pairs
import words
from family import Family, Operation, Strategy, signed


def run(kind, signs):
    """The wrapped value, and 1 if it is not the exact one. A borrow is subtracted. The carry input is unsigned."""
    def compile(shape):
        w = shape.outs[0]

        def read(x):
            return signed(x, w) if signs else x

        def both(a, b, c=0):
            x, y = read(a), read(b)
            exact = x + y + c if kind == "ADD" else x - y - c if kind == "SUB" else x * y
            low = exact & (1 << w) - 1
            return low, int(read(low) != exact)
        return both
    return compile


def wide_carry(outs, ins):
    """AMDGPU register banks can hold a carry in 32 bits. That MIR is valid, but the generic opcode does not say what the
    high bits are, so this model has no value for it."""
    return "unmodeled-type" if any(w != 1 for w in [*outs[1:], *ins[2:]]) else None


def types(outs, ins, extra):
    return ins[:2] == [outs[0]] * 2 and outs[1] == 1 and ins[2:] == [1] * (len(ins) - 2)


def operation(sign, kind, carry):
    names = ("carryLow", "carryOut") if carry else ("wrapped", "overflow")
    operands = " {2}" if carry else ""
    lean = tuple(f".{f} .{sign.lower()}{kind.lower()} {{0}} {{1}}{operands}" for f in names)
    return Operation(f"G_{sign}{kind}{'E' if carry else 'O'}", 3 if carry else 2, types, lean, run(kind, sign == "S"), True,
                     defined=True, gap=wide_carry, outs=lambda first, w: [first, 1])


FAMILY = Family(
    name="carries",
    operations=(
        *(operation(s, k, False) for s in "US" for k in ("ADD", "SUB", "MUL")),
        *(operation(s, k, True) for s in "US" for k in ("ADD", "SUB")),
    ),
    # `pairs` also proves statements with G_UDIVREM and G_SDIVREM (integration/pairs.py). `words` is about wide integers that
    # are split into words, as the legalizer makes them with carry chains (integration/words.py).
    strategies=(Strategy("pairs", 20, pairs.candidate, pairs.theorem), Strategy("words", 40, words.candidate, words.theorem)),
    tests=("test_multi_result", "test_integer_flows"),
    document="docs/families/carries.md",
    lemmas=("GMIR/Tuples.lean", "GMIR/Mono.lean", "GMIR/WordFolds.lean"),
)
