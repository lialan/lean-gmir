"""Check the bytes between two accesses of one pointer.

An allocated object has no hole (LangRef, "Allocated Objects"). If the old side accesses two bytes of one object, a counterexample
cannot depend on a missing permission for a byte between them. GMIR/MemoryRefute.lean has the rule (grantsSpans). A wrong value
and an access before the first or after the last old access stay REFUTED."""
import json
from pathlib import Path
import re
import subprocess
import sys

gm = ".lake/build/bin/gmir"
evidence = Path("object-bytes-evidence")
P, R, N, S = "PROVED", "REFUTED", "UNKNOWN", "UNSUPPORTED"
BETWEEN = ("no proof, and no counterexample in which the new side can access the bytes between two accesses of the old side: the "
           "pointers of these accesses are in one object")
MIXED, MASK = "unsupported mixed memory profile", "unsupported G_PTRMASK: a pointer result in a function with a memory access"
HEAD = """--- |
  target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-n32:64-S32-A5-G1"
  target triple = "amdgcn-amd-amdhsa"
"""
TAIL = """  attributes #0 = { "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }
...
"""
ZERO = ["%r:_(i32) = G_CONSTANT i32 0"]
# A pointer in two registers.
WORDS = ["%lo:_(i32) = COPY $vgpr2", "%hi:_(i32) = COPY $vgpr3"]
MERGED = [*WORDS, "%u:_(p1) = G_MERGE_VALUES %lo, %hi"]
TURNED = [*WORDS, "%u:_(p1) = G_MERGE_VALUES %hi, %lo"]
NUMBER = [*WORDS, "%m:_(i64) = G_MERGE_VALUES %lo, %hi", "%u:_(p1) = G_INTTOPTR %m"]


def at(base, offset, name, space):
    """The lines of an address and its register."""
    width = 32 if space in (3, 5, 6) else 64
    if not offset:
        return [], base
    return [f"%c{name}:_(i{width}) = G_CONSTANT i{width} {offset}",
            f"%q{name}:_(p{space}) = G_PTR_ADD {base}, %c{name}(i{width})"], f"%q{name}"


def load(name, bits, offset=0, base="%p", space=1, kind="load"):
    lines, place = at(base, offset, name, space)
    return [*lines, f"%{name}:_(i{bits}) = G_LOAD {place}(p{space}) :: ({kind} (s{bits}), align 1, addrspace {space})"]


def store(value, name, bits, offset=0, base="%p", space=1, align=1):
    lines, place = at(base, offset, name, space)
    return [*lines, f"G_STORE {value}(i{bits}), {place}(p{space}) :: (store (s{bits}), align {align}, addrspace {space})"]


def reads(first, second, *, base="%p", space=1):
    return [*load("a", 8, first, base, space), *load("b", 8, second, base, space), *ZERO]


def read(bits, offset=0, *, base="%p", space=1):
    return [*load("v", bits, offset, base, space), *ZERO]


def outer(space):
    """The bytes 0 and 3 of a word."""
    return [*load("a", 8, 0, space=space), *load("b", 8, 3, space=space), "%za:_(i32) = G_ZEXT %a", "%zb:_(i32) = G_ZEXT %b",
            "%k:_(i32) = G_CONSTANT i32 24", "%h:_(i32) = G_SHL %zb, %k", "%r:_(i32) = G_OR %za, %h"]


def word(space, *last):
    return [*load("v", 32, space=space), *last]


KEEP = ["%k:_(i32) = G_CONSTANT i32 -16776961", "%r:_(i32) = G_AND %v, %k"]
ALL = ["%r:_(i32) = COPY %v"]
BYTES = ["%x:_(i32) = COPY $vgpr6", "%x8:_(i8) = G_TRUNC %x"]


def two_stores(space):
    return [*BYTES, *store("%x8", "a", 8, space=space), *store("%x8", "b", 8, 3, space=space), *ZERO]


def one_store(space):
    return [*BYTES, "%m:_(i32) = G_MERGE_VALUES %x8, %x8, %x8, %x8", *store("%m", "v", 32, space=space), *ZERO]


def kernel(*middle):
    """A kernel with a pointer of address space 6 and a store to the stack."""
    return ["%s:_(p5) = COPY $vgpr0", "%g:_(p1) = COPY $vgpr2_vgpr3", "%w:_(p1) = COPY $vgpr4_vgpr5", *BYTES,
            "%z:_(p6) = COPY $sgpr0", *load("t", 8, 4, "%z", 6), *store("%x8", "s", 8, base="%s", space=5), *middle,
            *store("%t", "g", 8, base="%g")]


SIX = [*load("a", 8, 0, "%z", 6), *load("b", 8, 9, "%z", 6)]
UPPER = [*load("a", 8, 2, "%z", 6), *load("b", 8, 9, "%z", 6)]
CAST = ["%y:_(p4) = G_ADDRSPACE_CAST %z"]
CASTS = [*load("a", 8, 0, "%y", 4), *load("b", 8, 9, "%y", 4)]
# The kernel stores a byte that the old side reads, or the byte in the hole.
KEPT = store("%a", "h", 8, base="%w")
HOLE = store("%d", "h", 8, base="%w")
VOLATILE = [*load("a", 8, kind="volatile load"), *load("b", 8, 3)]
VOLATILES = [*load("a", 8, 0, "%w", kind="volatile load"), *load("b", 8, 3, "%w", kind="volatile load")]


def masked(*middle):
    return ["%n:_(i64) = G_CONSTANT i64 -8", "%u:_(p1) = G_PTRMASK %p, %n(i64)", *middle]


# The bytes 0 and 1, and the bytes 4 to 7. The new side reads the bytes 2 and 3 and writes them back.
PARTS = ["%x:_(i32) = COPY $vgpr6", "%t:_(i16) = G_TRUNC %x", *store("%t", "a", 16, align=2), *store("%x", "b", 32, 4, align=2),
         *ZERO]
WHOLE = ["%x:_(i32) = COPY $vgpr6", *load("v", 64), "%k:_(i64) = G_CONSTANT i64 4294901760", "%m:_(i64) = G_AND %v, %k",
         "%t:_(i16) = G_TRUNC %x", "%e:_(i64) = G_ZEXT %t", "%z:_(i64) = G_ZEXT %x", "%d:_(i64) = G_CONSTANT i64 32",
         "%y:_(i64) = G_SHL %z, %d", "%o:_(i64) = G_OR %m, %e", "%w:_(i64) = G_OR %o, %y", *store("%w", "w", 64, align=2), *ZERO]

# The address space, the old side, the new side, the status in each direction, and the end of the new side for REFUTED. The other
# results have the reason.
CASES = {
    **{f"unused_p{s}": (s, reads(0, 3, space=s), read(32, space=s), N, P, BETWEEN) for s in (1, 3)},
    **{f"used_p{s}": (s, outer(s), word(s, *KEEP), N, P, BETWEEN) for s in (1, 3)},
    **{f"wrong_p{s}": (s, outer(s), word(s, *ALL), R, R, "returns") for s in (1, 3)},
    # The new store changes the bytes 1 and 2. That is the difference, and not a missing permission.
    **{f"store_p{s}": (s, two_stores(s), one_store(s), R, R, "returns") for s in (1, 3)},
    "store_p5": (5, two_stores(5), one_store(5), R, R, "returns"),
    # Nobody reads the private memory after a kernel. So only a missing permission could make a difference.
    "kernel_p5": (5, two_stores(5), one_store(5), N, N, BETWEEN),
    # In the other direction, one of the two reads is outside the bytes of the one old access.
    "hole_of_one": (1, reads(0, 2), read(16), N, R, BETWEEN),
    "inside": (1, reads(0, 9), read(32, 4), N, R, BETWEEN),
    "far": (1, reads(0, 4097), read(32, 2048), N, R, BETWEEN),
    "very_far": (1, reads(0, 1 << 20), read(32, 70000), N, R, BETWEEN),
    "before": (1, reads(4, 8), read(16, 2), R, R, "undefined"),
    "first_byte_out": (1, reads(4, 8), read(16, 3), R, R, "undefined"),
    "after": (1, reads(0, 3), read(16, 4), R, R, "undefined"),
    "last_byte_out": (1, reads(0, 3), read(16, 3), R, R, "undefined"),
    "across_the_end": (1, reads(0, 3), read(32, 1), R, R, "undefined"),
    "merged": (1, [*MERGED, *reads(0, 3, base="%u")], [*MERGED, *read(32, base="%u")], N, N, BETWEEN),
    "merged_other_order": (1, [*MERGED, *reads(0, 3, base="%u")], [*TURNED, *read(32, base="%u")], R, R, "undefined"),
    # The object of a pointer from an integer is not known.
    "number": (1, [*NUMBER, *reads(0, 3, base="%u")], [*NUMBER, *read(32, base="%u")], R, N, "undefined"),
    # These forms have no model. A verdict here must obey the rule: "masked" and "read_and_write" are right.
    "masked": (1, masked(*reads(0, 3, base="%u")), masked(*read(32, base="%u")), S, None, MASK),
    "read_and_write": (1, PARTS, WHOLE, S, None, MIXED),
    # A volatile access does not prove that another access is defined, so it must not permit the bytes between two accesses.
    "volatile_old": (1, [*VOLATILE, *ZERO], read(32), S, None,
                     "unsupported G_PTR_ADD: computed address in a function without a store"),
    "kernel_volatile": (1, kernel(*VOLATILES), kernel(*VOLATILES, *load("d", 8, 1, "%w")), S, None, "unsupported load"),
    # A pointer of address space 6. The tool makes its address from an integer, and the object is that of the captured pointer.
    "kernel_six": (6, kernel(*SIX), kernel(*SIX, *load("d", 8, 7, "%z", 6)), N, N, BETWEEN),
    "kernel_six_cast": (6, kernel(*SIX), kernel(*SIX, *CAST, *load("d", 8, 7, "%y", 4)), N, N, BETWEEN),
    "kernel_six_value": (6, kernel(*SIX, *KEPT), kernel(*SIX, *load("d", 8, 7, "%z", 6), *HOLE), R, R, "returns"),
    "kernel_six_before": (6, kernel(*UPPER), kernel(*UPPER, *load("d", 8, 1, "%z", 6)), R, N, "undefined"),
    "kernel_six_after": (6, kernel(*SIX), kernel(*SIX, *load("d", 8, 10, "%z", 6)), R, N, "undefined"),
    # Known wrong answer, W68. Wanted: no REFUTED. The rule does not follow a cast to address space 4.
    "kernel_six_old_cast": (6, kernel(*CAST, *CASTS), kernel(*CAST, *CASTS, *load("d", 8, 7, "%y", 4)), R, N, "undefined"),
    "store_between_loads": (1, [*BYTES, *reads(0, 3)], [*BYTES, *store("%x8", "c", 8, 1), *reads(0, 3)], S, None, MIXED),
}


def module(side):
    kinds = {name: "amdgpu_kernel void" if name.startswith("kernel") else "void" for name in CASES}
    text = HEAD + "".join(f"  define {kind} @{name}() #0 {{\n    unreachable\n  }}\n" for name, kind in kinds.items()) + TAIL
    for name, (space, *sides, _, _, _) in CASES.items():
        code = sides[side]
        if any(re.search(r"%p\b", line) for line in code):
            code = [f"%p:_(p{space}) = COPY {'$vgpr0' if space in (3, 5) else '$vgpr0_vgpr1'}", *code]
        live = sorted({line.split("COPY ")[1] for line in code if "COPY $" in line})
        result = any(line.startswith("%r:") for line in code)
        last = ["$vgpr16 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr16"] if result else ["S_ENDPGM 0"]
        lines = [f"liveins: {', '.join(live)}", *code, *last]
        text += f"---\nname: {name}\ntracksRegLiveness: true\nbody: |\n  bb.0:\n" + "".join(f"    {x}\n" for x in lines) + "...\n"
    return text


def run(*args, code):
    result = subprocess.run([gm, *args], capture_output=True, text=True)
    assert result.returncode == code, (args, result.returncode, result.stdout[:3000], result.stderr[:3000])
    return json.loads(result.stdout) if result.stdout else result.stderr


def check(rows):
    assert set(rows) == set(CASES), rows
    for name, (_, _, _, forward, reverse, detail) in CASES.items():
        row = rows[name]
        assert row.get("forwardStatus", row["status"]) == forward, (name, row)
        assert row.get("reverse", {}).get("status") == reverse, (name, row)
        if forward == R:
            assert row["ends"] == {"old": "returns", "new": detail}, (name, row)
        else:
            assert row["reason"] == detail, (name, row)


if __name__ == "__main__" and sys.argv[1] == "prove":
    for name, side in (("bytes-old.mir", 0), ("bytes-new.mir", 1)):
        Path(name).write_text(module(side))
    report = run("diff", "bytes-old.mir", "bytes-new.mir", "--strict-ci", "--output", evidence, code=4)
    check(report["runs"][0]["functions"])

if __name__ == "__main__" and sys.argv[1] == "replay":
    report = run("replay", "--strict", "--evidence", evidence, code=0)
    assert (report["status"], report["summary"]["verdict"]) == ("ACCEPTED", "REFUTED"), report
    # The groups come from the functions, so the evidence cannot lose or add a row.
    number = json.loads((evidence / "report.json").read_text())["runs"][0]["functions"]["last_byte_out"]["index"]
    path = evidence / f"binding-{number}.json"
    text = path.read_text()
    groups = json.loads(text)["objectAccesses"][0]
    assert len(groups) == 2 and groups[0][1] == groups[1][1], groups
    for changed in (groups[:1], [groups[0], [groups[1][0], groups[1][1] + 1]]):
        binding = json.loads(text)
        binding["objectAccesses"][0] = changed
        path.write_text(json.dumps(binding, sort_keys=True, separators=(",", ":")) + "\n")
        run("replay", "--strict", "--evidence", evidence, code=2)
    path.write_text(text)
    # The index width of a pointer of address space 6 also comes from the function.
    number = json.loads((evidence / "report.json").read_text())["runs"][0]["functions"]["kernel_six_before"]["index"]
    path = evidence / f"binding-{number}.json"
    text = path.read_text()
    binding = json.loads(text)
    assert {row[2] for row in binding["objectAccesses"][0]} == {32}, binding
    binding["objectAccesses"][0] = [row[:2] for row in binding["objectAccesses"][0]]
    path.write_text(json.dumps(binding, sort_keys=True, separators=(",", ":")) + "\n")
    run("replay", "--strict", "--evidence", evidence, code=2)
    path.write_text(text)
