"""Check one memory access against its parts.

The legalizer divides an access into smaller accesses at the same pointer plus constants. GMIR/MemorySplit.lean checks each byte,
each alignment and each value. The reverse direction of each pair is a merge of adjacent accesses."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
evidence = Path("split-access"), Path("split-access-aarch64")
P, R, N, S = "PROVED", "REFUTED", "UNKNOWN", "UNSUPPORTED"
HEADS = ('--- |\n  target triple = "amdgcn-amd-amdhsa"\n', '--- |\n  target triple = "aarch64"\n')
TAIL = '  attributes #0 = { "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }\n...\n'
V4, V2 = "<4 x s32>", "<2 x s32>"


def load(name, size, *, base="%p", type="s32", op="G_LOAD", align=1, volatile="", space="1"):
    return f"%{name}:_({type}) = {op} {base}(p{space}) :: ({volatile}load ({size}), align {align}, addrspace {space})"


def store(value, size, *, base="%p", type="s32", align=1, volatile="", space="1"):
    return f"G_STORE %{value}({type}), {base}(p{space}) :: ({volatile}store ({size}), align {align}, addrspace {space})"


def at(offset, name="q", flags="", base="%p", space="1"):
    return [f"%o{name}:_(s64) = G_CONSTANT i64 {offset}", f"%{name}:_(p{space}) = {flags}G_PTR_ADD {base}, %o{name}(s64)"]


def constant(name, value):
    return f"%{name}:_(s32) = G_CONSTANT i32 {value}"


def join(high="%b", low="%a", by=16):
    return [constant("k", by), f"%s:_(s32) = G_SHL {high}, %k(s32)", f"%r:_(s32) = G_OR %s, {low}"]


def high(by=16, source="%x"):
    return [constant("k", by), f"%h:_(s32) = G_LSHR {source}, %k(s32)"]


WHOLE = [load("r", "s32", align=4)]
SHORT = {"op": "G_ZEXTLOAD"}
LOW = load("a", "s16", align=4, **SHORT)
HIGH = load("b", "s16", base="%q", align=2, **SHORT)
WORD = [store("x", "s32", align=4)]
DOWN, UP = store("x", "s16", align=4), store("h", "s16", base="%q", align=2)
VECTOR = [load("r", V4, type=V4, align=16)]
PARTS = [load("a", V2, type=V2, align=16), *at(8), load("b", V2, type=V2, base="%q", align=8)]
SMALL = [load("n", "s24", type="s24"), "%r:_(s32) = G_ANYEXT %n(s24)"]
BYTES = [load("a", "s16", **SHORT), *at(2), load("b", "s8", base="%q")]
# AMDGPU can read byte 3 too, because the alignment is 4 (MemoryEffect.block).
SHORTER = [load("r", "s24", align=4, **SHORT)]
MASKED = ["%t:_(s32) = G_OR %s, %a", constant("m", 0xffffff), "%r:_(s32) = G_AND %t, %m"]
COVER = [LOW, *at(2), HIGH, *join()[:2], *MASKED]

# The old body, the new body, and the answers of the two directions.
LOADS = {
    "halves": (WHOLE, [LOW, *at(2), HIGH, *join()], P, P),
    # The old access shows that the sums do not wrap, and that the address of an old part is not poison.
    "no_wrap": (WHOLE, [LOW, *at(2, flags="nuw "), HIGH, *join()], P, P),
    "last_first": (WHOLE, [*at(2, flags="nuw "), HIGH, LOW, *join()], P, P),
    # Base + 2 is not the lowest address, and the sum with -2 wraps.
    "wraps": ([*at(2), load("r", "s32", base="%q")],
              [*at(2), load("a", "s16", base="%q", **SHORT), *at(4, "t"), *at(-2, "u", "nuw ", "%t"),
               load("b", "s16", base="%t", **SHORT), *join()], P, N),
    "wraps_used": ([load("r", "s32")],
                   [load("a", "s16", **SHORT), *at(4, "t"), *at(-2, "u", "nuw ", "%t"),
                    load("b", "s16", base="%u", **SHORT), *join()], R, N),
    "lost_byte": (WHOLE, [LOW, *at(2), load("b", "s8", base="%q", **SHORT), *join()], R, R),
    "exchanged": (WHOLE, [LOW, *at(2), HIGH, *join("%a", "%b")], R, R),
    "wrong_offset": (WHOLE, [LOW, *at(3), load("b", "s16", base="%q", **SHORT), *join()], R, R),
    "aligned_more": ([load("r", "s32", align=2)], [LOW, *at(2), HIGH, *join()], R, P),
    # The parts permit only an alignment of 2, and the merge needs 4.
    "aligned_less": (WHOLE, [load("a", "s16", align=2, **SHORT), *at(2), HIGH, *join()], P, R),
    "overlap": (WHOLE, [LOW, *at(1), load("b", "s16", base="%q", **SHORT), *join()], R, R),
    # The two parts read byte 1 two times. As the old side, they give two names for this byte.
    "overlap_right": (WHOLE, [LOW, *at(1), load("b", "s24", base="%q", **SHORT), *join(by=8)], P, N),
    # The parts together read the aligned block of the old load. No part is wider than the old load.
    "block": (SHORTER, COVER, N, P),
    "block_wrong": (SHORTER, [LOW, *at(2), HIGH, *join()], R, R),
    "block_aligned_less": ([load("r", "s24", align=2, **SHORT)],
                           [load("a", "s16", align=2, **SHORT), *at(2), HIGH, *join()[:2], *MASKED], R, None),
    # An undefined high bit on the new side: this form has no counterexample then.
    "block_extended": (SHORTER, [load("w", "s16", align=4), constant("l", 0xffff), "%a:_(s32) = G_AND %w, %l", *at(2),
                                 load("b", "s16", base="%q", align=2), *join()[:2], *MASKED], N, None),
    # The block of a load of 4 bytes has 4 bytes, also if the alignment is 8.
    "block_end": ([load("r", "s32", align=8)],
                  [load("a", "s16", align=8, **SHORT), *at(2), HIGH, *join(), *at(4, "e"),
                   load("d", "s8", base="%e", **SHORT)], R, P),
    "volatile": ([load("r", "s32", volatile="volatile ")], [LOW, *at(2), HIGH, *join()], S, None),
    # The high byte of the old G_ANYEXT is undefined. A G_LOAD that is smaller than its result has the same rule.
    "extended": (SMALL, [*BYTES, *join()], P, None),
    "extended_wrong": (SMALL, [*BYTES, *join(by=8)], N, None),
}
STORES = {
    "store_halves": (WORD, [*high(), *at(2), DOWN, UP], P, P),
    "store_no_wrap": (WORD, [*high(), *at(2, flags="nuw "), UP, DOWN], P, P),
    "store_lost": (WORD, [*high(), *at(2), DOWN, store("h", "s8", base="%q")], R, R),
    "store_exchanged": (WORD, [*high(), *at(2), store("h", "s16", align=4), store("x", "s16", base="%q")], R, R),
    "store_offset": (WORD, [*high(), *at(3), DOWN, store("h", "s16", base="%q")], R, R),
    "store_aligned": ([store("x", "s32", align=2)], [*high(), *at(2), DOWN, UP], R, P),
    "store_overlap": (WORD, [*high(), *at(1), DOWN, store("h", "s16", base="%q")], R, R),
    # The second store writes byte 1 again, with the same value.
    "store_again": (WORD, [*high(8), *at(1), DOWN, store("h", "s24", base="%q")], P, P),
    # A store never has the permission for the aligned block.
    "store_block": ([store("x", "s24", align=4)], [*high(), *at(2), DOWN, UP], R, None),
    "store_volatile": ([store("x", "s32", volatile="volatile ")], [*high(), *at(2), DOWN, UP], S, None),
}
VECTORS = {
    "vector": (VECTOR, [*PARTS, f"%r:_({V4}) = G_CONCAT_VECTORS %a, %b"], P, P),
    "vector_exchanged": (VECTOR, [*PARTS, f"%r:_({V4}) = G_CONCAT_VECTORS %b, %a"], R, R),
}


def body(name, lines, target):
    scalar = "$w0" if target else "$vgpr0"
    entry = "%p:_(p0) = COPY $x0" if target else "%p:_(p1) = COPY $vgpr6_vgpr7"
    if target:
        lines = [line.replace("(p1)", "(p0)").replace(", addrspace 1", "") for line in lines]
    if name in STORES:
        entry += f"\n  %x:_(s32) = COPY {'$w1' if target else scalar}"
        end = ["RET_ReallyLR" if target else "S_ENDPGM 0"]
    elif name in VECTORS:
        end = ["$vgpr0_vgpr1_vgpr2_vgpr3 = COPY %r", "S_ENDPGM 0, implicit $vgpr0_vgpr1_vgpr2_vgpr3"]
    else:
        end = [f"{scalar} = COPY %r", ("RET_ReallyLR" if target else "S_ENDPGM 0,") + f" implicit {scalar}"]
    lives = ", ".join(word for word in entry.split() if word.startswith("$"))
    return f"---\nname: {name}\nbody: |\n  bb.0:\n  liveins: {lives}\n  {entry}\n" + "".join(f"  {line}\n" for line in [*lines, *end]) + "...\n"


# The AArch64 functions show that the proof has no condition about the target. The aligned block has one: only AMDGPU can read it.
CASES = LOADS | STORES | VECTORS, {
    **{name: (LOADS | STORES)[name] for name in ("halves", "exchanged", "store_halves", "store_exchanged")},
    "block": (SHORTER, COVER, R, P),
}


def run(*args, code):
    done = subprocess.run([gm, *map(str, args)], stdout=subprocess.PIPE, text=True)
    assert done.returncode == code, done
    return json.loads(done.stdout)


def write(target):
    files = [Path(f"{evidence[target]}-{side}.mir") for side in (0, 1)]
    for side, path in enumerate(files):
        path.write_text(HEADS[target] + "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in CASES[target])
                        + (TAIL if not target else TAIL.split("}\n")[0].split("{")[0] + "{ nounwind }\n...\n")
                        + "".join(body(name, case[side], target) for name, case in CASES[target].items()))
    return files


def check(target, report):
    rows = report["runs"][0]["functions"]
    assert set(rows) == set(CASES[target])
    for name, (_, _, *wants) in CASES[target].items():
        row = rows[name]
        found = row.get("forwardStatus", row["status"]), row.get("reverse", {}).get("status")
        assert found[0] == wants[0] and wants[1] in (None, found[1]), (name, wants, row)
        if found[0] == P:
            assert "refines_of_divided" in (evidence[target] / row["claim"]).read_text(), row
        if found[0] == R:
            assert row["scope"] == "Function" and row["witness"], row
        if name == "block" and found[0] == N:
            assert "aligned block" in row["reason"], row


if __name__ == "__main__" and sys.argv[1] == "prove":
    for target, out in enumerate(evidence):
        check(target, run("diff", *write(target), "--strict-ci", "--output", out, code=4))
if __name__ == "__main__" and sys.argv[1] == "replay":
    for out in evidence:
        assert run("replay", "--strict", "--evidence", out, code=0)["status"] == "ACCEPTED", out
