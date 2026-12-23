"""The real vector input of 27C18 and its changed variants. tests/test_vector_flow.py and tests/batch_c.py use them.

`gmir pass` runs the AMDGPU legalizer and the pre-legalizer combiner of `llc` on tests/codegen/vectors.mir. A variant is
the pair of snapshots of one run with one changed text in each function, so that one lane is wrong.

UPSTREAM is a test of the AMDGPU post-legalizer combiner in LLVM. The file is byte for byte that of the model pin
(`test_vector_flow.Provenance`), so nobody wrote or selected its functions for this project.
"""
import re

from flag_cases import PROVED, VALID
import legal_mir
import region_fixtures as fx
from test_vector import entry_types, flat, lanes_of
from region_core.storage import view

INPUT = fx.ROOT / "tests/codegen/vectors.mir"
PIN = "37a1706d0eac1774701a0a44d9fb4fa542f56fde"
UPSTREAM = fx.ROOT / "tests/codegen/postlegalizer-combiner-buildvector-identities.mir"
UPSTREAM_PATH = "llvm/test/CodeGen/AMDGPU/GlobalISel/" + UPSTREAM.name
LEGALIZER, COMBINER, POSTLEGALIZER = 0, 1, "upstream"
RUNS, UPSTREAM_RUNS = ["-run-pass=legalizer", "-run-pass=amdgpu-prelegalizer-combiner"], ["-run-pass=amdgpu-postlegalizer-combiner"]
# The run, the function, the sides with the change, one change of the text, and the lane that it makes wrong.
CHANGED = dict(
    add_lanes=(LEGALIZER, "head", "G_ADD %4, %6", "G_ADD %4, %5", [1]),
    select_lanes=(LEGALIZER, "head", "G_SELECT %17(i1), %7, %9", "G_SELECT %17(i1), %9, %7", [1]),
    reduce_add=(LEGALIZER, "head", "G_ADD %4, %5", "G_ADD %4, %4", [0]),
    shuffle_lanes=(COMBINER, "head", "G_BUILD_VECTOR %4(i32), %5(i32)", "G_BUILD_VECTOR %4(i32), %6(i32)", [1]),
    # The same change in both snapshots: the fact of the combiner is then wrong for lane 1 only.
    masked_in_arm=(COMBINER, "both", "G_BUILD_VECTOR %3(i32), %3(i32)", "G_BUILD_VECTOR %3(i32), %2(i32)", [1]),
    masked_join=(COMBINER, "head", "G_BUILD_VECTOR %3(i32), %3(i32)", "G_BUILD_VECTOR %3(i32), %2(i32)", [1]))

# The functions of UPSTREAM. The combiner does not change two of them. It fills an undefined lane in the last two: this is right, and
# the tool has no verdict for it.
SAME = "NO_GMIR_CHANGE"
UPSTREAM_CASES = dict(v2s16_trunc_same_bitcast_lshr16=PROVED, v2s16_trunc_different_bitcast_lshr16=PROVED, v2s16_same_bitcast_lshr16=PROVED,
                      v2s16_trunc_same_bitcast_lshr8_nocombine=SAME, v2s16_same_bitcast_lshr8_nocombine=SAME,
                      v2s16_undefhi=VALID, v2s32_undefhi=VALID)
# The combiner returns the source vector. Here its result has lane 0 in both lanes, as if the shift had no effect. The old side is
# the capture of the untouched LLVM test, and only the result of the pass is wrong.
CHANGED_UPSTREAM = {n: (POSTLEGALIZER, "head", "    $vgpr0 = COPY %src(<2 x s16>)\n",
                        "    %low:_(s32) = G_BITCAST %src(<2 x s16>)\n    %wrong:_(<2 x s16>) = G_BUILD_VECTOR_TRUNC %low(s32), %low(s32)\n"
                        "    $vgpr0 = COPY %wrong(<2 x s16>)\n", [1]) for n, x in UPSTREAM_CASES.items() if x == PROVED}
VARIANTS = CHANGED | CHANGED_UPSTREAM


def variant(k, before, after):
    """The two snapshots of run `k` with the changes of VARIANTS. Only the changed functions stay."""
    out = []
    for side, text in (("base", before), ("head", after)):
        head, *parts = re.split(r"(?m)^(?=---\nname: )", text)
        kept = [head]
        for part in parts:
            name = re.match(r"---\nname: +(\S+)", part)[1]
            if name in VARIANTS and VARIANTS[name][0] == k:
                _, where, old, new, _ = VARIANTS[name]
                if where in (side, "both"):
                    if part.count(old) != 1:
                        raise AssertionError((name, side, old, part))
                    part = part.replace(old, new)
                kept.append(part)
        out.append("".join(kept))
    return out


def module_of(text):
    """The module part of a snapshot: data layout, target and IR. llc writes the path of its input there, and only the folder of it
    can differ between two runs."""
    head = re.split(r"(?m)^(?=---\nname: )", text)[0]
    return re.sub(r"""(?m)^(  ; ModuleID = '|  source_filename = ")[^'"\n]*/""", r"\1", head)


def parts_of(text):
    """The complete text of each function of a snapshot."""
    return {re.match(r"---\nname: +(\S+)", x)[1]: x.rstrip("\n") for x in re.split(r"(?m)^(?=---\nname: )", text)[1:]}


def differences(name, captured, changed):
    """What is wrong with the two sides of a variant. `captured` has the snapshots of the pass. Only the change of VARIANTS is allowed."""
    _, where, old, new, _ = VARIANTS[name]
    for side, before, after in zip(("base", "head"), captured, changed, strict=True):
        if module_of(before) != module_of(after):
            yield f"{name}: the module part of the {side} side is not that of the capture"
        want = parts_of(before)[name]
        if where in (side, "both"):
            want = want.replace(old, new)
        if parts_of(after)[name] != want:
            yield f"{name}: the {side} side is not the capture" + (" with the one change" if where in (side, "both") else "")


def functions_of(text):
    """The body lines of each function of a snapshot."""
    out = {}
    for part in re.split(r"(?m)^(?=---\nname: )", text)[1:]:
        body = part.partition("\nbody:")[2].partition("\n")[2].partition("\n...")[0]
        out[re.match(r"---\nname: +(\S+)", part)[1]] = body.splitlines()
    return out


def values(types, inputs):
    """The input registers of the interpreter from the input of a refutation. A lane that it does not name is poison."""
    out = {r: None if lanes_of(t)[0] is None else [None] * lanes_of(t)[0] for r, t in types.items()}
    for place, x in inputs.items():
        register, form = view(place)
        if form is None:
            out[register] = x
        else:
            out[register][int(re.search(r"\[(\d+):", place)[1])] = x
    return out


def lanes(sides, inputs):
    """All observed lanes of the two functions for the input of a refutation, in the interpreter of the tests."""
    from test_vector_flow import run
    # The interpreter knows registers with a number and the types `iN`, and it needs an end. A function without one gives its
    # physical registers.
    sides = [fx.number([re.sub(r"\bs(\d+)\b", r"i\1", s.strip()) for s in x if s.strip()]) for x in sides]
    if not any("S_ENDPGM" in s or "SI_RETURN" in s for s in sides[0]):
        sides = [[s for s in legal_mir.valid([s for s in x if not s.startswith(("liveins", "bb."))]) if not s.startswith("liveins")] for x in sides]
    given = values(entry_types(*sides), inputs)
    return [[y for x in run(side, given).values() for y in flat(x)] for side in sides]


def wrong(old, new):
    """The lanes with a defined value on the old side and another value on the new side."""
    return [j for j, (a, b) in enumerate(zip(old, new, strict=True)) if a not in (None, b)]
