"""Check the types and the register banks that an AMDGPU function can have.

A scalar has one poison state, also if it has more than 256 bits. An integral pointer has only its bits if no access uses it
as the address. Each group has a pair with a proof and a pair in which the computation is different."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
evidence = Path("value-types-evidence")
P, R = "PROVED", "REFUTED"
TYPES = "requires integer LLT and modeled bank"
HEAD = """--- |
  target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-n32:64-S32-A5-G1-ni:7"
  target triple = "amdgcn-amd-amdhsa"
"""
TAIL = """  attributes #0 = { "target-cpu"="gfx1100" }
...
"""
X = "%x:_(s32) = COPY $vgpr0"
TO = "%p:_(p1) = COPY $vgpr0_vgpr1"


def tuple_(first, count):
    return "$" + "_".join(f"vgpr{i}" for i in range(first, first + count))


def extended(words, high, low="%x"):
    """The s32 value %x and the s32 value %h in all higher words."""
    return [X, high, f"%r:_(s{32 * words}) = G_MERGE_VALUES {', '.join([low + '(s32)'] + ['%h(s32)'] * (words - 1))}"]


def constant_words(words):
    """An s512 constant from the words that are not zero."""
    lines = ["%z:_(s32) = G_CONSTANT i32 0"] + [f"%c{i}:_(s32) = G_CONSTANT i32 {value}" for i, value in words.items()]
    return [*lines, "%r:_(s512) = G_MERGE_VALUES " + ", ".join(f"%c{i}(s32)" if i in words else "%z(s32)" for i in range(16))]


def seen(lines, *types):
    return [*lines, "S_ENDPGM 0, implicit " + (", implicit ".join(types) if types else "%r")]


def word(*lines):
    return [*lines, "$vgpr0 = COPY %r"]


def undefined(type_):
    return f"%u:_({type_}) = G_IMPLICIT_DEF"


def stored(type_, *lines, count=1, value="%v", stored_type=None, space=1, bank="_"):
    """Store a value that comes from the registers after $vgpr1."""
    return [TO, f"%v:{bank}({type_}) = COPY {tuple_(2, count)}", *lines,
            f"G_STORE {value}, %p(p1) :: (store ({stored_type or type_}), align 4, addrspace {space})"]


def lanes(first, second):
    return ["%i:_(<2 x s32>) = G_BITCAST %v(<2 x p3>)", "%a:_(s32), %b:_(s32) = G_UNMERGE_VALUES %i(<2 x s32>)",
            f"G_STORE {first}(s32), %p(p1) :: (store (s32), addrspace 1)", "%k:_(s64) = G_CONSTANT i64 4",
            "%q:_(p1) = nuw inbounds G_PTR_ADD %p, %k(s64)", f"G_STORE {second}(s32), %q(p1) :: (store (s32), addrspace 1)"]


def moved(space, *extra, op="G_SEXTLOAD"):
    """Load a byte of private memory and store it with its sign in another address space."""
    first, pointer = (1, "$vgpr0") if space != 1 else (2, "$vgpr0_vgpr1")
    return [f"%p:_(p{space}) = COPY {pointer}", f"%q:_(p5) = COPY $vgpr{first}",
            f"%v:_(s16) = {op} %q(p5) :: (load (s8), addrspace 5)", *extra,
            f"G_STORE {'%w' if extra else '%v'}(s16), %p(p{space}) :: (store (s16), addrspace {space})"]


NEXT = "%k:_(s16) = G_CONSTANT i16 {}", "%w:_(s16) = G_ADD %v, %k"
ZERO = "%h:_(s32) = G_CONSTANT i32 0"
# The old side, the new side, and the status or the reason of UNSUPPORTED.
CASES = {
    # LegalizerHelper makes these parts.
    "zext_512": (seen([X, "%r:_(s512) = G_ZEXT %x"]), seen(extended(16, ZERO)), P),
    "zext_512_wrong": (seen([X, "%r:_(s512) = G_ZEXT %x"]), seen(extended(16, "%h:_(s32) = G_CONSTANT i32 1")), R),
    "zext_1024": (seen([X, "%r:_(s1024) = G_ZEXT %x"]), seen(extended(32, ZERO)), P),
    "anyext_1024": (seen([X, "%r:_(s1024) = G_ANYEXT %x"]), seen(extended(32, ZERO)), P),
    "anyext_wrong": (seen([X, "%r:_(s512) = G_ANYEXT %x"]), seen(extended(16, ZERO, low="%h")), R),
    "merge_512": ([f"%a:_(s256) = COPY {tuple_(0, 8)}", f"%b:_(s256) = COPY {tuple_(8, 8)}", "%r:_(s512) = G_MERGE_VALUES %a(s256), %b(s256)",
                   f"{tuple_(0, 16)} = COPY %r"],
                  [f"%a:_(s256) = COPY {tuple_(0, 8)}", f"%b:_(s256) = COPY {tuple_(8, 8)}", "%c:_(s256) = COPY %b",
                   "%r:_(s512) = G_MERGE_VALUES %a(s256), %c(s256)", f"{tuple_(0, 16)} = COPY %r"], P),
    "merge_512_wrong": ([f"%a:_(s256) = COPY {tuple_(0, 8)}", f"%b:_(s256) = COPY {tuple_(8, 8)}",
                         "%r:_(s512) = G_MERGE_VALUES %a(s256), %b(s256)", f"{tuple_(0, 16)} = COPY %r"],
                        [f"%a:_(s256) = COPY {tuple_(0, 8)}", f"%b:_(s256) = COPY {tuple_(8, 8)}",
                         "%r:_(s512) = G_MERGE_VALUES %b(s256), %a(s256)", f"{tuple_(0, 16)} = COPY %r"], R),
    # Bit 300 and the sign bit are in high words of the constant.
    "constant_512": (seen([f"%r:_(s512) = G_CONSTANT i512 {2**300 - 2**511}"]), seen(constant_words({9: 2**12, 15: -2**31})), P),
    "constant_512_wrong": (seen([f"%r:_(s512) = G_CONSTANT i512 {2**300 - 2**511}"]), seen(constant_words({9: 2**12})), R),
    "above_limit": (seen([undefined("s2080"), "%r:_(s32) = G_TRUNC %u(s2080)"]), seen(["%r:_(s32) = G_IMPLICIT_DEF"]), TYPES),
    # The only choice of each side is its first instruction.
    "pick_narrower": (word(undefined("s448"), "%r:_(s32) = G_EXTRACT %u(s448), 0"), word("%r:_(s32) = G_IMPLICIT_DEF"), P),
    "pick_wider": (word(undefined("s2048"), "%r:_(s32) = G_TRUNC %u(s2048)"), word(undefined("s1024"), "%r:_(s32) = G_TRUNC %u(s1024)"), P),
    "pick_wide_target": (word(undefined("s2048"), "%r:_(s32) = G_TRUNC %u(s2048)"), word(undefined("s512"), "%r:_(s32) = G_TRUNC %u(s512)"), P),
    "pick_extended": (word("%r:_(s32) = G_IMPLICIT_DEF"), word(undefined("s16"), "%r:_(s32) = G_ZEXT %u(s16)"), P),
    "pick_wrong": (word(undefined("s16"), "%r:_(s32) = G_ZEXT %u(s16)"), word("%r:_(s32) = G_IMPLICIT_DEF"), None),
    # An undefined integral pointer has arbitrary bits.
    "undefined_p0": (["%r:_(p0) = G_IMPLICIT_DEF", "$vgpr0_vgpr1 = COPY %r"], ["%u:_(p0) = G_IMPLICIT_DEF", "%r:_(p0) = COPY %u", "$vgpr0_vgpr1 = COPY %r"], P),
    "undefined_p999": (["%r:_(p999) = G_IMPLICIT_DEF", "$vgpr0_vgpr1 = COPY %r"],
                       ["%u:_(p999) = G_IMPLICIT_DEF", "%r:_(p999) = COPY %u", "$vgpr0_vgpr1 = COPY %r"], P),
    "undefined_null": (word("%r:_(p3) = G_IMPLICIT_DEF"), word("%r:_(p3) = G_CONSTANT i32 0"), P),
    "undefined_wrong": (word("%r:_(p3) = G_CONSTANT i32 0"), word("%r:_(p3) = G_IMPLICIT_DEF"), R),
    "undefined_space": (seen(["%r:_(p0) = G_IMPLICIT_DEF"]), seen(["%r:_(p1) = G_IMPLICIT_DEF"]), "return register"),
    "undefined_p7": (["%r:_(p7) = G_IMPLICIT_DEF", f"{tuple_(0, 5)} = COPY %r"],
                     ["%u:_(p7) = G_IMPLICIT_DEF", "%r:_(p7) = COPY %u", f"{tuple_(0, 5)} = COPY %r"],
                     "non-integral pointer in address space 7"),
    # A pointer as the stored value.
    "stored_p4": (stored("p4", count=2), stored("p4", "%i:_(s64) = G_PTRTOINT %v(p4)", count=2, value="%i(s64)", stored_type="s64"), P),
    "stored_p4_wrong": (stored("p4", count=2),
                        stored("p4", "%i:_(s64) = G_PTRTOINT %v(p4)", "%k:_(s64) = G_CONSTANT i64 1", "%j:_(s64) = G_XOR %i, %k",
                               count=2, value="%j(s64)", stored_type="s64"), R),
    "stored_p999": (stored("p999", count=2), stored("p999", "%i:_(s64) = G_PTRTOINT %v(p999)", count=2, value="%i(s64)", stored_type="s64"), P),
    "stored_part": (stored("p4", count=2, stored_type="s32"),
                    stored("p4", "%i:_(s64) = G_PTRTOINT %v(p4)", count=2, value="%i(s64)", stored_type="s32"), "unsupported store"),
    "stored_lanes": (stored("<2 x p3>", count=2), stored("<2 x p3>", *lanes("%a", "%b"), count=2)[:-1], P),
    "stored_lanes_wrong": (stored("<2 x p3>", count=2), stored("<2 x p3>", *lanes("%b", "%a"), count=2)[:-1], R),
    # One store on each side, with other lanes.
    "stored_regrouped": (stored("<2 x p0>", count=4),
                         stored("<2 x p0>", "%i:_(<4 x s32>) = G_BITCAST %v(<2 x p0>)", count=4, value="%i(<4 x s32>)", stored_type="<4 x s32>"), P),
    "stored_regrouped_wrong": (stored("s64", count=2),
                               stored("s64", "%a:_(s32), %b:_(s32) = G_UNMERGE_VALUES %v(s64)", "%i:_(<2 x s32>) = G_BUILD_VECTOR %b(s32), %a(s32)",
                                      count=2, value="%i(<2 x s32>)", stored_type="<2 x s32>"), R),
    "stored_bank": (stored("p4", count=2, bank="vgpr"), stored("p4", "%i:vgpr(s64) = G_PTRTOINT %v(p4)", count=2, value="%i(s64)", stored_type="s64", bank="vgpr"),
                    "width, class or bank of a stored pointer"),
    # The address is also the stored value.
    "stored_address": ([TO, "G_STORE %p(p1), %p(p1) :: (store (p1), addrspace 1)"],
                       [TO, "%i:_(s64) = G_PTRTOINT %p(p1)", "G_STORE %i(s64), %p(p1) :: (store (s64), addrspace 1)"], "unsupported store"),
    # A load of private memory before the store.
    "moved_global": (moved(1, NEXT[0].format(0), NEXT[1]), moved(1), P),
    "moved_local": (moved(3, NEXT[0].format(0), NEXT[1]), moved(3), P),
    "moved_private": (moved(5, NEXT[0].format(0), NEXT[1]), moved(5), P),
    "moved_wrong": (moved(1, NEXT[0].format(0), NEXT[1]), moved(1, NEXT[0].format(1), NEXT[1]), R),
    "moved_sign": (moved(3), moved(3, op="G_ZEXTLOAD"), R),
    # No model has this bank, this register class or these views of one register.
    "other_bank": (seen([X, "%r:agpr(s32) = COPY %x"]), seen(["%r:agpr(s32) = COPY $vgpr0"]), TYPES),
    "other_class": (seen(["%x:vgpr_32(s32) = COPY $vgpr0", "%r:_(s32) = COPY %x"]), seen(["%r:_(s32) = COPY $vgpr0"]), TYPES),
    "overlap": (seen([f"%a:_(s512) = COPY {tuple_(0, 16)}", f"%b:_(s512) = COPY {tuple_(8, 16)}", "%r:_(s512) = G_ADD %a, %b"]),
                seen([f"%a:_(s512) = COPY {tuple_(0, 16)}", f"%b:_(s512) = COPY {tuple_(8, 16)}", "%r:_(s512) = G_ADD %b, %a"]),
                "overlapping GPU views"),
}
# The properties of the new side. The instructions of the two sides have the same meaning.
PROPERTIES = {
    "legalized": ("legalized: true", P),
    "failed": ("legalized: true\nfailedISel: true", "the two sides have different machine function properties"),
    "bank": ("regBankSelected: true", "the two sides have different machine function properties"),
}


def module(side):
    names = [*CASES, *PROPERTIES]
    text = HEAD + "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in names) + TAIL
    for name in names:
        fields = ""
        if name in CASES:
            lines = CASES[name][side]
        else:
            lines = word(X, ZERO, "%r:_(s32) = G_ADD %x, %h") if not side else word(f"%r:{'vgpr' if name == 'bank' else '_'}(s32) = COPY $vgpr0")
            fields = PROPERTIES[name][0] + "\n" if side else ""
        live = sorted({unit for line in lines if "= COPY $" in line for unit in line.split("COPY $")[1].split("_")})
        entry = "    liveins: " + ", ".join("$" + unit for unit in live) + "\n" if live else ""
        text += f"---\nname: {name}\n{fields}tracksRegLiveness: true\nbody: |\n  bb.0:\n{entry}" + "".join(f"    {line}\n" for line in lines) + "...\n"
    return text


if sys.argv[1] == "prove":
    for side, path in enumerate(("types-old.mir", "types-new.mir")):
        Path(path).write_text(module(side))
    result = subprocess.run([gm, "diff", "types-old.mir", "types-new.mir", "--forward", "--output", evidence], capture_output=True, text=True)
    assert result.returncode == 4, (result.returncode, result.stdout[:3000], result.stderr[:3000])
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    wrong = []
    for name, expected in [*((name, case[2]) for name, case in CASES.items()), *((name, case[1]) for name, case in PROPERTIES.items())]:
        row = rows[name]
        if expected is None:
            good = row["status"] in ("REFUTED", "UNKNOWN")
        elif expected in (P, R):
            good = row["status"] == expected and row["scope"] == "Function"
        else:
            good = row["status"] == "UNSUPPORTED" and row["reason"] == expected
        if not good:
            wrong.append((name, expected, row["status"], row.get("reason")))
    assert not wrong, wrong
else:
    replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", evidence]))
    assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
