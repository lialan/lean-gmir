"""Bitwise logic and permutations of bits and bytes."""
from family import Family, Operation, node, same


def disjoint(x):
    """The operands have no common bit."""
    return node("G_ICMP:eq", 1, node("G_AND", x.w, x.a, x.b), x.zero)


def either(shape):
    if "disjoint" in shape.flags:
        return lambda a, b: None if a & b else a | b
    return lambda a, b: a | b


def binary(name, lean, run, flags=None):
    return Operation(name, 2, same, f".bin .{lean} {{0}} {{1}}", run, True, flags=flags, defined=True)


def byte_swap(outs, ins, extra):
    return ins[0] == outs[0] and outs[0] % 16 == 0


def inverted_guard(suffix, guard):
    """Input of CombinerHelper's i1 branch inversion, checked by EdgeContract.invert."""
    match suffix:
        case [(1, k, ("lit", 1, "1")), (1, d, ("op", "G_XOR", 1, [("in", r, 1), ("in", t, 1)]))]:
            if d == guard and r != k == t:
                return r
    return None


FAMILY = Family(
    name="logic",
    operations=(
        binary("G_AND", "«and»", lambda shape: lambda a, b: a & b),
        binary("G_OR", "«or»", either, dict(disjoint=disjoint)),
        binary("G_XOR", "xor", lambda shape: lambda a, b: a ^ b),
        Operation("G_BSWAP", 1, byte_swap, ".reverse true {0}",
                  lambda shape: lambda a, w=shape.ins[0]: int.from_bytes(a.to_bytes(w // 8, "little"), "big"), True, defined=True),
        Operation("G_BITREVERSE", 1, same, ".reverse false {0}",
                  lambda shape: lambda a, w=shape.ins[0]: int(f"{a:0{w}b}"[::-1], 2), True, defined=True),
        Operation("G_ORC_B", 1, same, ".orc {0}",
                  lambda shape: lambda a, w=shape.ins[0]: sum(255 << k for k in range(0, w, 8) if a >> k & 255), True),
    ),
    tests=("test_flags", "test_region_alignment", "test_preisel_composition", "tests/PreISelComposition.lean"),
    document="docs/families/logic.md",
    lemmas=("GMIR/BitOps.lean", "GMIR/Orc.lean", "GMIR/MaskFolds.lean"),
)
