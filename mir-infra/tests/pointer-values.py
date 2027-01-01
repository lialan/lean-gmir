"""Check loaded pointers that are only values.

The legalizer loads the bits of a pointer with integer types and makes the pointer with G_INTTOPTR, G_MERGE_VALUES or G_BITCAST.
mir-infra/gmir/PointerValues.cpp gives such a pointer the integer type of its bits. A pointer that is an address keeps its type."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
evidence = Path("pointer-values")
P, R, S = "PROVED", "REFUTED", "UNSUPPORTED"
HEAD = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
TAIL = '  attributes #0 = { "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }\n...\n'
V2P1, V2P3, V4, V2 = "<2 x p1>", "<2 x p3>", "<4 x s32>", "<2 x s32>"
LOAD = "unsupported load"
SPACE = "the two sides have a result with another pointer type"


def load(name, type, *, memory=None, base="%p(p1)", align=8, volatile="", space="1"):
    return f"%{name}:_({type}) = G_LOAD {base} :: ({volatile}load ({memory or type}), align {align}, addrspace {space})"


HIGH = ["%o:_(s64) = G_CONSTANT i64 4", "%q:_(p1) = nuw inbounds G_PTR_ADD %p, %o(s64)", load("b", "s32", base="%q(p1)", align=4)]
WORDS = [load("a", "s32"), *HIGH]
CAST4, CAST2 = f"%r:_({V2P1}) = G_BITCAST %v({V4})", f"%r:_({V2P3}) = G_BITCAST %v({V2})"


def lanes(order):
    """The words of the vector in the given order."""
    names = [f"%w{i}" for i in range(len(order))]
    type = V4 if len(order) == 4 else V2
    return [load("u", type), f"{names[0]}:_(s32), " + ", ".join(f"{name}:_(s32)" for name in names[1:]) + f" = G_UNMERGE_VALUES %u({type})",
            f"%v:_({type}) = G_BUILD_VECTOR " + ", ".join(names[i] + "(s32)" for i in order)]


P1, P3 = [load("r", "p1")], [load("r", "p3")]
LANES1, LANES3 = [load("r", V2P1)], [load("r", V2P3)]
PAIR, WORD, QUAD = "$vgpr0_vgpr1", "$vgpr0", "$vgpr0_vgpr1_vgpr2_vgpr3"
# The output register (or none for a virtual result), the old body, the new body, and the answers of the two directions.
CASES = {
    "integer": (PAIR, P1, [load("a", "s64"), "%r:_(p1) = G_INTTOPTR %a(s64)"], P, P),
    "integer_result": (PAIR, [load("a", "p1"), "%r:_(s64) = G_PTRTOINT %a(p1)"], [load("r", "s64")], P, P),
    "merged": (PAIR, P1, [*WORDS, "%r:_(p1) = G_MERGE_VALUES %a(s32), %b(s32)"], P, P),
    "merged_exchanged": (PAIR, P1, [*WORDS, "%r:_(p1) = G_MERGE_VALUES %b(s32), %a(s32)"], R, R),
    "lanes_p1": (QUAD, LANES1, [load("v", V4), CAST4], P, P),
    "lanes_p1_exchanged": (QUAD, LANES1, [*lanes((2, 3, 0, 1)), CAST4], R, R),
    "lanes_p1_words": (QUAD, LANES1, [*lanes((1, 0, 3, 2)), CAST4], R, R),
    "lanes_p3": (PAIR, LANES3, [load("v", V2), CAST2], P, P),
    "lanes_p3_exchanged": (PAIR, LANES3, [*lanes((1, 0)), CAST2], R, R),
    "virtual": (None, P3, [load("a", "s32"), "%r:_(p3) = G_INTTOPTR %a(s32)"], P, P),
    # The pointer has another width, so its high half is zero.
    "width": (PAIR, P1, [load("a", "p3"), "%b:_(s32) = G_PTRTOINT %a(p3)", "%c:_(s64) = G_ZEXT %b(s32)", "%r:_(p1) = G_INTTOPTR %c(s64)"],
              R, None),
    "width_lost": (WORD, P3, [load("a", "s64"), "%r:_(p3) = G_INTTOPTR %a(s64)"], S, None),
    "space": (PAIR, P1, [load("r", "p4")], S, None),
    "space_virtual": (None, P3, [load("r", "p5")], S, None),
    "space_lanes": (PAIR, LANES3, [load("r", "<2 x p5>")], S, None),
    "integer_virtual": (None, P3, [load("r", "s32")], S, None),
    "space_memory": (PAIR, P1, [load("r", "p1", memory="p4")], S, None),
    # The loaded pointer is the address of a second load.
    "address": (WORD, [load("a", "p1"), load("r", "s32", base="%a(p1)")],
                [load("i", "s64"), "%a:_(p1) = G_INTTOPTR %i(s64)", load("r", "s32", base="%a(p1)")], S, None),
    "sum": (PAIR, [load("a", "p1"), "%o:_(s64) = G_CONSTANT i64 0", "%r:_(p1) = G_PTR_ADD %a, %o(s64)"], P1, S, None),
    "volatile": (PAIR, [load("r", "p1", volatile="volatile ")], [load("a", "s64"), "%r:_(p1) = G_INTTOPTR %a(s64)"], S, None),
    "non_integral": (QUAD, [load("r", "p8")], [load("v", V4), f"%i:_(s128) = G_BITCAST %v({V4})", "%r:_(p8) = G_INTTOPTR %i(s128)"], S, None),
}
REASONS = {"space": SPACE, "space_virtual": SPACE, "space_lanes": SPACE, "integer_virtual": SPACE, "space_memory": LOAD, "address": LOAD,
           "volatile": LOAD, "non_integral": "non-integral pointer in address space 8"}


def body(name, output, lines):
    end = [f"{output} = COPY %r", f"S_ENDPGM 0, implicit {output}"] if output else ["S_ENDPGM 0, implicit %r"]
    lines = ["%p:_(p1) = COPY $vgpr6_vgpr7", *lines, *end]
    return f"---\nname: {name}\nbody: |\n  bb.0:\n  liveins: $vgpr6_vgpr7\n" + "".join(f"  {line}\n" for line in lines) + "...\n"


def run(*args, code):
    done = subprocess.run([gm, *map(str, args)], stdout=subprocess.PIPE, text=True)
    assert done.returncode == code, done
    return json.loads(done.stdout)


def write():
    files = [Path(f"{evidence}-{side}.mir") for side in (0, 1)]
    for side, path in enumerate(files):
        path.write_text(HEAD + "".join(f"  define amdgpu_kernel void @{name}() #0 {{ ret void }}\n" for name in CASES) + TAIL
                        + "".join(body(name, case[0], case[1 + side]) for name, case in CASES.items()))
    return files


def check(report):
    rows = report["runs"][0]["functions"]
    assert set(rows) == set(CASES)
    for name, (_, _, _, *wants) in CASES.items():
        row = rows[name]
        found = row.get("forwardStatus", row["status"]), row.get("reverse", {}).get("status")
        assert found[0] == wants[0] and wants[1] in (None, found[1]), (name, wants, row)
        if found[0] == R:
            assert row["scope"] == "Function" and row["witness"], row
        if name in REASONS:
            assert row["reason"] == REASONS[name], row


if __name__ == "__main__" and sys.argv[1] == "prove":
    check(run("diff", *write(), "--strict-ci", "--output", evidence, code=4))
if __name__ == "__main__" and sys.argv[1] == "replay":
    assert run("replay", "--strict", "--evidence", evidence, code=0)["status"] == "ACCEPTED"
