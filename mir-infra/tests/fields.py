"""Check G_EXTRACT and G_INSERT for fields that are not complete lanes, for pointers, and for choices of another width."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

gm = ".lake/build/bin/gmir"
IN = {"x": "$vgpr0_vgpr1", "b": "$vgpr2", "w": "$vgpr0_vgpr1_vgpr2_vgpr3", "q": "$vgpr4_vgpr5"}
WORDS = {"x": [64], "b": [32], "w": [128], "q": [64]}


def halves(*order):
    """An s64 from the s16 pieces x0 to x3 of %x and b0 and b1 of %b."""
    return ["%x0:_(s16), %x1:_(s16), %x2:_(s16), %x3:_(s16) = G_UNMERGE_VALUES %x(s64)",
            "%b0:_(s16), %b1:_(s16) = G_UNMERGE_VALUES %b(s32)",
            "%r:_(s64) = G_MERGE_VALUES " + ", ".join(f"%{p}{'' if i else '(s16)'}" for i, p in enumerate(order))]


def lanes(*order):
    """A <4 x s16> from the same pieces. %x is a <4 x s16>."""
    lines = halves(*order)
    return [lines[0].replace("%x(s64)", "%x(<4 x s16>)"), lines[1],
            lines[2].replace("%r:_(s64) = G_MERGE_VALUES", "%r:_(<4 x s16>) = G_BUILD_VECTOR")]


def words(result, source, part, count, *order):
    """A 128-bit value from the 32-bit pieces w0 to w3 of %w and q0 and q1 of %q."""
    build = "G_MERGE_VALUES" if result[0] != "<" else "G_BUILD_VECTOR"
    return ["%w0:_(s32), %w1:_(s32), %w2:_(s32), %w3:_(s32) = G_UNMERGE_VALUES %w(" + source + ")",
            "%q0:_(s32), %q1:_(s32) = G_UNMERGE_VALUES %q(" + part + ")",
            f"%r:_({result}) = {build} " + ", ".join(f"%{p}{'' if i else '(s32)'}" for i, p in enumerate(order))]


def insert(ty, part, at, source="x", value="b"):
    return [f"%r:_({ty}) = G_INSERT %{source}, %{value}({part}), {at}"]


def extract(ty, source, at, value="x"):
    return [f"%r:_({ty}) = G_EXTRACT %{value}({source}), {at}"]


def masked(at):
    """LegalizerHelper::lowerInsert for an s16 at the bit `at` of an s32."""
    mask = ~(0xffff << at) & 0xffffffff
    return ["%t:_(s16) = G_TRUNC %b(s32)", "%e:_(s32) = G_ZEXT %t(s16)", f"%s:_(s32) = G_CONSTANT i32 {at}",
            "%h:_(s32) = G_SHL %e, %s(s32)", f"%m:_(s32) = G_CONSTANT i32 {mask - (mask >> 31 << 32)}",
            "%a:_(s32) = G_AND %y, %m", "%r:_(s32) = G_OR %a, %h"]


def masked_word(at):
    """LegalizerHelper::lowerInsert for an s32 at the bit `at` of an s64."""
    mask = ~(0xffffffff << at) & 0xffffffffffffffff
    return ["%e:_(s64) = G_ZEXT %b(s32)", f"%s:_(s32) = G_CONSTANT i32 {at}", "%h:_(s64) = G_SHL %e, %s(s32)",
            f"%m:_(s64) = G_CONSTANT i64 {mask - (mask >> 63 << 64)}", "%a:_(s64) = G_AND %x, %m", "%r:_(s64) = G_OR %a, %h"]


def half(at):
    return ["%t:_(s16) = G_TRUNC %b(s32)", f"%r:_(s32) = G_INSERT %y, %t(s16), {at}"]


def shifted(at):
    """LegalizerHelper::lowerExtract for an s16 at the bit `at` of a <2 x s16>."""
    return ["%i:_(s32) = G_BITCAST %b(<2 x s16>)", f"%s:_(s32) = G_CONSTANT i32 {at}", "%h:_(s32) = G_LSHR %i, %s(s32)",
            "%t:_(s16) = G_TRUNC %h(s32)", "%r:_(s32) = G_ZEXT %t(s16)"]


def crossing(at):
    return [f"%t:_(s16) = G_EXTRACT %b(<2 x s16>), {at}", "%r:_(s32) = G_ZEXT %t(s16)"]


def one_poison(extra):
    """Lane 3 of the source is poison. The field is in the lanes 1 and 2."""
    return ["%x0:_(s16), %x1:_(s16), %x2:_(s16), %x3:_(s16) = G_UNMERGE_VALUES %x(s64)", "%z:_(s16) = G_CONSTANT i16 0",
            "%o:_(s32) = G_CONSTANT i32 99", "%p:_(s16) = G_SHL %z, %o(s32)",
            "%v:_(<4 x s16>) = G_BUILD_VECTOR %x0(s16), %x1, %x2, %p", *extra]


INSERTED = ["%i:_(<4 x s16>) = G_INSERT %v, %b(s32), 16",
            "%i0:_(s16), %i1:_(s16), %i2:_(s16), %i3:_(s16) = G_UNMERGE_VALUES %i(<4 x s16>)"]
LOW = one_poison([*INSERTED, "%r:_(s32) = G_MERGE_VALUES %i0(s16), %i1"])
LOW_RIGHT = ["%x0:_(s16), %x1:_(s16), %x2:_(s16), %x3:_(s16) = G_UNMERGE_VALUES %x(s64)",
             "%b0:_(s16), %b1:_(s16) = G_UNMERGE_VALUES %b(s32)", "%r:_(s32) = G_MERGE_VALUES %x0(s16), %b0"]
S, V = "s64", "<4 x s16>"
Q, W = "s128", "<4 x s32>"
# Name to the types of the inputs, the type and register of the result, the old body and the new body.
RIGHT = {
    "scalar_first": ({"x": S, "b": "s32"}, S, insert(S, "s32", 0), halves("b0", "b1", "x2", "x3")),
    "scalar_middle": ({"x": S, "b": "s32"}, S, insert(S, "s32", 16), masked_word(16)),
    "scalar_last": ({"x": S, "b": "s32"}, S, insert(S, "s32", 32), halves("x0", "x1", "b0", "b1")),
    "scalar_lanes": ({"x": S, "b": "s32"}, V, extract(V, Q, 16, "big"), None),
    "mask_first": ({"y": "s32", "b": "s32"}, "s32", half(0), masked(0)),
    "mask_odd": ({"y": "s32", "b": "s32"}, "s32", half(1), masked(1)),
    "mask_last": ({"y": "s32", "b": "s32"}, "s32", half(16), masked(16)),
    "vector_middle": ({"x": V, "b": "s32"}, V, insert(V, "s32", 16), lanes("x0", "b0", "b1", "x3")),
    "vector_last": ({"x": V, "b": "s32"}, V, insert(V, "s32", 32), lanes("x0", "x1", "b0", "b1")),
    "vector_wide": ({"w": W, "q": S}, W, insert(W, S, 32, "w", "q"), words(W, W, S, 4, "w0", "q0", "q1", "w3")),
    "extract_cross_1": ({"b": "<2 x s16>"}, "s32", crossing(1), shifted(1)),
    "extract_cross_15": ({"b": "<2 x s16>"}, "s32", crossing(15), shifted(15)),
    "other_lane_poison": ({"x": S, "b": "s32"}, "s32", LOW, LOW_RIGHT),
    "pointer_part": ({"x": "p0", "b": "s32"}, "p0", insert("p0", "s32", 32),
                     ["%l:_(s32), %h:_(s32) = G_UNMERGE_VALUES %x(p0)", "%r:_(p0) = G_MERGE_VALUES %l(s32), %b"]),
    "pointer_words": ({"w": W, "q": "p0"}, W, insert(W, "p0", 32, "w", "q"), words(W, W, "p0", 4, "w0", "q0", "q1", "w3")),
    "pointer_lane": ({"w": "<2 x p0>", "q": "p0"}, "<2 x p0>", insert("<2 x p0>", "p0", 64, "w", "q"),
                     ["%l:_(p0), %h:_(p0) = G_UNMERGE_VALUES %w(<2 x p0>)", "%r:_(<2 x p0>) = G_BUILD_VECTOR %l(p0), %q"]),
    "pointer_result": ({"x": S}, "p3", extract("p3", S, 32),
                       ["%l:_(s32), %h:_(s32) = G_UNMERGE_VALUES %x(s64)", "%r:_(p3) = G_INTTOPTR %h(s32)"]),
    "pointer_source": ({"x": "p0"}, "s32", extract("s32", "p0", 32), ["%l:_(s32), %r:_(s32) = G_UNMERGE_VALUES %x(p0)"]),
}
BIG = ["%c:_(s64) = G_ANYEXT %b(s32)"]
RIGHT["scalar_lanes"] = ({"w": Q}, V, extract(V, Q, 16, "w"),
                         ["%w0:_(s16), %w1:_(s16), %w2:_(s16), %w3:_(s16), %w4:_(s16), %w5:_(s16), %w6:_(s16), %w7:_(s16) = "
                          "G_UNMERGE_VALUES %w(s128)", "%r:_(<4 x s16>) = G_BUILD_VECTOR %w1(s16), %w2, %w3, %w4"])
# The new side has the field at another offset, in another order, or with a poison lane.
WRONG = {
    "scalar_first": halves("b0", "b1", "x3", "x2"),
    "scalar_middle": halves("x0", "b1", "b0", "x3"),
    "scalar_last": halves("x1", "x0", "b0", "b1"),
    "scalar_lanes": [line.replace("%w1(s16), %w2, %w3, %w4", "%w1(s16), %w2, %w3, %w5") for line in RIGHT["scalar_lanes"][3]],
    "mask_first": masked(1),
    "mask_odd": masked(0),
    "mask_last": masked(15),
    "vector_middle": lanes("x0", "b1", "b0", "x3"),
    "vector_last": lanes("x0", "x1", "b0", "x3"),
    "vector_wide": words(W, W, S, 4, "w0", "q1", "q0", "w3"),
    "extract_cross_1": shifted(2),
    "extract_cross_15": shifted(14),
    "other_lane_poison": [*one_poison(INSERTED), "%r:_(s32) = G_MERGE_VALUES %i0(s16), %i3"],
    "pointer_part": ["%l:_(s32), %h:_(s32) = G_UNMERGE_VALUES %x(p0)", "%r:_(p0) = G_MERGE_VALUES %b(s32), %h"],
    "pointer_words": words(W, W, "p0", 4, "q0", "q1", "w2", "w3"),
    "pointer_lane": ["%l:_(p0), %h:_(p0) = G_UNMERGE_VALUES %w(<2 x p0>)", "%r:_(<2 x p0>) = G_BUILD_VECTOR %q(p0), %h"],
    "pointer_result": ["%l:_(s32), %h:_(s32) = G_UNMERGE_VALUES %x(s64)", "%r:_(p3) = G_INTTOPTR %l(s32)"],
    "pointer_source": ["%r:_(s32), %h:_(s32) = G_UNMERGE_VALUES %x(p0)"],
}
# A pointer field in a pointer keeps the address space and covers a complete lane.
OPEN = {
    "other_space": ({"x": "p0"}, "p3", extract("p3", "p0", 0), "pointer field in another pointer"),
    "pointer_cross": ({"w": "<2 x p0>", "q": "p0"}, "<2 x p0>", insert("<2 x p0>", "p0", 32, "w", "q"), "pointer field in another pointer"),
}
PICK = "%{}:_({}) = G_IMPLICIT_DEF"


def pair(first, second):
    return f"%r:_(<2 x s32>) = G_BUILD_VECTOR %{first}(s32), %{second}"


# A wider pick of the new side gives narrower picks of the old side.
PICKS = {
    "lanes_from_word": ({}, "<2 x s32>", [PICK.format("u", "<2 x s8>"), "%r:_(<2 x s32>) = G_ANYEXT %u(<2 x s8>)"],
                        [PICK.format("d", "s32"), pair("d", "d")]),
    "lanes_from_lanes": ({}, "<2 x s32>", [PICK.format("u", "<2 x s8>"), "%r:_(<2 x s32>) = G_ANYEXT %u(<2 x s8>)"],
                         [PICK.format("r", "<2 x s32>")]),
}
NARROW = [PICK.format("u", "<2 x s8>"), "%r:_(<2 x s32>) = G_ZEXT %u(<2 x s8>)"]
SHARED = [PICK.format("u", "<2 x s8>"), "%a:_(s8), %b:_(s8) = G_UNMERGE_VALUES %u(<2 x s8>)", "%c:_(s32) = G_ZEXT %a(s8)", pair("c", "c")]
MASK = ["%m:_(s32) = G_CONSTANT i32 255", "%c:_(s32) = G_AND %d, %m", "%f:_(s32) = G_AND %e, %m", pair("c", "f")]
PICKS_WRONG = {
    # The old side has zeros in the high bits.
    "high_bits": ({}, "<2 x s32>", NARROW, [PICK.format("r", "<2 x s32>")]),
    # One choice of the old side cannot give two independent choices.
    "shared_choice": ({}, "<2 x s32>", SHARED, [PICK.format("d", "s32"), PICK.format("e", "s32"), *MASK]),
}
SIZES = {"s32": 1, "p3": 1, "<2 x s16>": 1, "s64": 2, "p0": 2, V: 2, "<2 x s32>": 2, Q: 4, W: 4, "<2 x p0>": 4}


def function(name, inputs, result, body):
    registers = {**IN, "y": "$vgpr3"}
    lines = ["liveins: " + ", ".join(registers[k] for k in inputs)] if inputs else []
    lines += [f"%{k}:_({ty}) = COPY {registers[k]}" for k, ty in inputs.items()]
    out = "$" + "_".join(f"vgpr{i}" for i in range(SIZES[result]))
    lines += [*body, f"{out} = COPY %r({result})", f"S_ENDPGM 0, implicit {out}"]
    return f"---\nname: {name}\nbody: |\n  bb.0:\n" + "".join(f"    {line}\n" for line in lines) + "...\n"


def diff(cases, out, codes):
    paths = []
    for side in (0, 1):
        text = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
        text += "".join(f"  define void @{n}() #0 {{ ret void }}\n" for n in cases)
        text += '  attributes #0 = { "target-cpu"="gfx1100" }\n...\n'
        text += "".join(function(n, inputs, result, bodies[side]) for n, (inputs, result, *bodies) in cases.items())
        paths.append(Path(f"{out}-{side}.mir"))
        paths[-1].write_text(text)
    proc = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--output", out], capture_output=True, text=True)
    assert proc.returncode in codes, (proc.returncode, proc.stdout, proc.stderr)
    if proc.returncode == 2:
        return proc.stderr
    run, = json.loads(proc.stdout)["runs"]
    assert set(run["functions"]) == set(cases)
    return run["functions"]


if sys.argv[1] == "prove":
    for cases, out in ((RIGHT, "fields-right"), (PICKS, "fields-picks")):
        for name, row in diff(cases, out, {0}).items():
            assert (row["status"], row["scope"], row["direction"]) == ("PROVED", "Function", "new_refines_old"), (name, row)
    wrong = {name: (inputs, result, old, WRONG[name]) for name, (inputs, result, old, _) in RIGHT.items()}
    for name, row in diff(wrong, "fields-wrong", {4}).items():
        assert (row["status"], row["scope"]) == ("REFUTED", "Function"), (name, row)
    for name, row in diff(PICKS_WRONG, "fields-picks-wrong", {3, 4, 5, 6}).items():
        assert row["status"] in ("REFUTED", "UNKNOWN", "UNSUPPORTED"), (name, row)
    changed = {name: (inputs, result, body, [*body, "%n:_(s32) = G_CONSTANT i32 0"])
               for name, (inputs, result, body, _) in OPEN.items()}
    for name, row in diff(changed, "fields-open", {3}).items():
        assert (row["status"], row["reason"]) == ("UNSUPPORTED", OPEN[name][3]), (name, row)
    # A field past the end of the register is not valid MIR.
    past = {"past": ({"x": V, "b": "s32"}, V, insert(V, "s32", 48), insert(V, "s32", 32))}
    print(diff(past, "fields-past", {2, 3}))
else:
    for path in ("fields-right", "fields-picks", "fields-wrong"):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", path]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
