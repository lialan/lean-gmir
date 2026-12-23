"""MIR pairs in which a function uses two views of one physical register.

`build` has functions that read an argument from a register and return the result in a part of it, or in the same
register with another type. This is the usual form of AMDGPU code. The format and the expectations are those of
flag_cases.py. `aliased` has functions in which a value depends on a write to another view. A graph with one value for
each name does not show this, so there is no verdict for the function and none for a region.
"""
import region_fixtures as fx
from flag_cases import PROVED, REFUTED

V2, V4 = "<2 x i32>", "<4 x i32>"
P0, P1, Q0 = "$vgpr0_vgpr1", "$vgpr2_vgpr3", "$vgpr0_vgpr1_vgpr2_vgpr3"


def code(lines, *places):
    """The lines with numbers, and a return of the places."""
    text = [s.strip() for s in lines.strip().splitlines()]
    return fx.number([*text, "SI_RETURN " + ", ".join("implicit " + p for p in places)])


def build():
    out = {}

    def add(name, start, source, target, wrong, end, *places):
        old, new, bad = (code("\n".join((start, x, end)), *places) for x in (source, target, wrong))
        out[name], out[name + "_wrong"] = (old, new, PROVED), (old, bad, REFUTED)

    vector = f"%v:_({V2}) = COPY {P0}"
    low = "$vgpr0 = COPY %r(i32)"
    parts = f"%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %v({V2})\n"
    # An argument in $vgpr0_vgpr1 and a result in $vgpr0.
    add("lane_to_part", vector, f"%r = G_EXTRACT_VECTOR_ELT %v({V2}), #1", parts + "%r = COPY %b(i32)", parts + "%r = COPY %a(i32)", low, "$vgpr0")
    # The form of legalize-extract-vector-elt.mir: an index register, and a result in the first register of the vector.
    add("index_to_part", vector + "\n%n = COPY $vgpr2\n%i = G_AND %n, #1", f"%r = G_EXTRACT_VECTOR_ELT %v({V2}), %i(i32)",
        parts + "%c:_(i1) = G_ICMP intpred(eq), %i(i32), #0\n%r = G_SELECT %c(i1), %a, %b",
        parts + "%c:_(i1) = G_ICMP intpred(eq), %i(i32), #0\n%r = G_SELECT %c(i1), %b, %a", low, "$vgpr0")
    # The form of legalize-concat-vectors.mir: two arguments, and a result that covers both of them.
    second = f"%w:_({V2}) = COPY {P1}"
    lanes = parts + parts.replace("%v", "%w").replace("%a", "%x").replace("%b", "%y")
    add("parts_to_whole", vector + "\n" + second, f"%r:_({V4}) = G_CONCAT_VECTORS %v({V2}), %w({V2})",
        lanes + f"%r:_({V4}) = G_BUILD_VECTOR %a(i32), %b(i32), %x(i32), %y(i32)",
        lanes + f"%r:_({V4}) = G_BUILD_VECTOR %a(i32), %b(i32), %y(i32), %x(i32)", f"{Q0} = COPY %r({V4})", Q0)
    # One register with two types: the argument is a vector and the result is an integer, and the other way round.
    add("vector_to_integer", vector, f"%r:_(i64) = G_BITCAST %v({V2})", parts + "%r:_(i64) = G_MERGE_VALUES %a(i32), %b(i32)",
        parts + "%r:_(i64) = G_MERGE_VALUES %b(i32), %a(i32)", f"{P0} = COPY %r(i64)", P0)
    halves = "%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %x(i64)\n"
    add("integer_to_vector", f"%x:_(i64) = COPY {P0}", f"%r:_({V2}) = G_BITCAST %x(i64)",
        halves + f"%r:_({V2}) = G_BUILD_VECTOR %a(i32), %b(i32)", halves + f"%r:_({V2}) = G_BUILD_VECTOR %b(i32), %a(i32)",
        f"{P0} = COPY %r({V2})", P0)

    # Two exits. Each one writes the register that it observes.
    def exits(one, two):
        return fx.number(["bb.0:", "successors: %bb.1, %bb.2", f"liveins: {P0}, $vgpr2", f"%v:_({V2}) = COPY {P0}", "%n = COPY $vgpr2",
                          *parts.strip().splitlines(), "%c:_(i1) = G_ICMP intpred(eq), %n(i32), #0", "G_BRCOND %c(i1), %bb.2", "G_BR %bb.1",
                          "bb.1:", one, "$vgpr0 = COPY %r(i32)", "SI_RETURN implicit $vgpr0",
                          "bb.2:", two, "$vgpr0 = COPY %s(i32)", "SI_RETURN implicit $vgpr0"])
    old = exits("%r = G_ADD %a, %a", "%s = G_XOR %b, #0")
    out["two_exits"] = old, exits("%r = G_SHL %a, #1", "%s = COPY %b(i32)"), PROVED
    out["two_exits_wrong"] = old, exits("%r = G_SHL %a, #1", "%s = COPY %a(i32)"), REFUTED
    return out


def aliased():
    """{name: (source, target)}. The two functions of each pair without `wrong` are equal on the machine."""
    wide = "%x:_(i64) = COPY $vgpr4_vgpr5\n"
    pair = f"%v:_({V2}) = COPY $vgpr4_vgpr5\n"
    use = "$vgpr6 = COPY %r(i32)"
    back = "%r = COPY $vgpr0\n"
    rows = dict(
        # The review of the draft: the write of 64 bits gives $vgpr0 its value, and $vgpr0 is no free input.
        scalar=(wide + f"{P0} = COPY %x(i64)\n" + back, wide + "%r = G_TRUNC %x(i64)\n"),
        scalar_wrong=(wide + f"{P0} = COPY %x(i64)\n" + back,
                      wide + "%k = G_CONSTANT i32 32\n%h:_(i64) = G_LSHR %x, %k(i32)\n%r = G_TRUNC %h(i64)\n"),
        vector=(pair + f"{P0} = COPY %v({V2})\n" + back, pair + f"%r = G_EXTRACT_VECTOR_ELT %v({V2}), #0\n"),
        # One register, first as an integer and then as a vector.
        shape=(wide + f"{P0} = COPY %x(i64)\n%v:_({V2}) = COPY {P0}\n%r = G_EXTRACT_VECTOR_ELT %v({V2}), #0\n", wide + "%r = G_TRUNC %x(i64)\n"),
        # A write to a part, and then a read of the whole register.
        whole=("%y = COPY $vgpr4\n%z = COPY $vgpr5\n$vgpr0 = COPY %y(i32)\n$vgpr1 = COPY %z(i32)\n"
               f"%v:_({V2}) = COPY {P0}\n%r = G_EXTRACT_VECTOR_ELT %v({V2}), #1\n", "%z = COPY $vgpr5\n%r = COPY %z(i32)\n"))
    out = {n: tuple(code(x + use, "$vgpr6") for x in both) for n, both in rows.items()}

    # The read is in a later block than the write.
    def late(read):
        return fx.number(["bb.0:", "successors: %bb.1", "liveins: $vgpr4_vgpr5", *(wide + f"{P0} = COPY %x(i64)").splitlines(), "G_BR %bb.1",
                          "bb.1:", "liveins: $vgpr0_vgpr1", *read.splitlines(), use, "SI_RETURN implicit $vgpr6"])
    out["later_block"] = late("%r = COPY $vgpr0"), late("%r = G_TRUNC %x(i64)")
    return out


__all__ = ["PROVED", "REFUTED", "aliased", "build"]
