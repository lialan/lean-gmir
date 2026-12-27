"""Vector shapes and instruction annotations shared by all lane lowerings."""
import re

VECTOR = re.compile(r"<([1-9][0-9]*) x (?:[si]([1-9][0-9]*)|(f16|bf16|f32|f64))>")
# A longer vector stays opaque. The number of instructions is a multiple of the number of lanes.
MAX_LANES = 64
MAX_WIDTH = 256
FLOATS = frozenset(("f16", "bf16", "f32", "f64"))
NONDETERMINISTIC = "nondeterministic-value"


def shape(ty):
    """(lanes, element width) of a fixed-length vector that this file models, or None.

    LLT has no vector with one lane: it is a scalar.
    """
    m = VECTOR.fullmatch(ty or "")
    n, w = (int(m[1]), int(m[2] or m[3].lstrip("bf"))) if m else (0, 0)
    return (n, w) if 2 <= n <= MAX_LANES and w <= MAX_WIDTH else None


def lane_type(ty):
    """The type of one lane of a vector type that `shape` accepts. A floating-point lane keeps its format."""
    m = VECTOR.fullmatch(ty)
    return m[3] or f"i{m[2]}"


def scalar(ty):
    """The width of an integer type, or None."""
    m = re.fullmatch(r"i([1-9][0-9]*)", ty)
    return int(m[1]) if m and int(m[1]) <= MAX_WIDTH else None


def moves(ins):
    """The instruction is a lane of a vector COPY, so it only passes a value on."""
    return "~" in ins["id"]


def computes(ins):
    """The instruction is a part of a vector operation."""
    return ":" in ins["id"]


def typed(ins):
    """The operand and result types of a vector operation. They stay in the key of an opaque instruction."""
    return f"[{', '.join(r['type'] for r in ins['reads'])} -> {', '.join(ins['defs'])}]"


def untyped(key):
    """(key, operand types, result types) of an opaque instruction whose key has the types of `typed`, or None."""
    m = re.fullmatch(r"(.*) \[(.*) -> (.*)\]", key)
    return (m[1], *([t for t in m[k].split(", ") if t] for k in (2, 3))) if m else None
