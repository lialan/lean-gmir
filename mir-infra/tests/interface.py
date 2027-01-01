"""Check function pairs with a virtual interface: gmir diff OLD.mir NEW.mir --interface FILE.

The interface file has the header lines of a rewrite and one line for the types of the results:

    inputs %x:_(i8), %y:_(i8)
    pre required(%y, 0xfe)
    ret i8

Each function is one block. It starts with one G_IMPLICIT_DEF for each input, in the order of the inputs line,
and ends with one FAKE_USE that lists the results in the order of the ret line. The position of a G_IMPLICIT_DEF selects
its input, and a register cannot have the name of a different input. An input can be any value of its
type, poison included, unless a pre line limits it. A pre line has the meaning that it has in a rewrite. If the
lines contradict each other, each claim is true and the status is PROVED, as for a rewrite. One file applies to
all functions of the pair. Memory, physical registers, effects and operations without a bit-exact meaning are
outside the interface."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

gm = ".lake/build/bin/gmir"
P, R, U, N = "PROVED", "REFUTED", "UNSUPPORTED", "UNKNOWN"
CODES = {P: 0, U: 3, N: 5}
BYTE = "%c:_(i8) = G_CONSTANT i8 {}\n"
ADD = BYTE.format(1) + "%r:_(i8) = {}G_ADD %x, %c"
QUOTIENT = "%r:_(i8) = G_UDIV %x, %y"
ONE = "%r:_(i1) = G_CONSTANT i1 true"
SAME = "%r:_(i1) = G_ICMP intpred(eq), %x(i8), %x"
ROOT = "%s:_(f32) = G_FSQRT %x"
SUBTRACT = "%r:_(f32) = nnan ninf nsz G_FSUB %x, %y"
FACTS = ("nonzero(%a)", "powerof2(%b)", "signbit(%d, 1)", "urange(%e, 3, 9)", "srange(%f, -3, 5)", "ranges(%g, 0, 5)",
         "signbits(%h, 4)", "align(%i, 8)", "ult(%j, %k)", "masks(%l, %m, true)", "udivfits(%n, %o, 4)", "fpclasses(%p, 3)")


NO_FORMAT = "unsupported floating-point class fact on %x: type {} does not name an IEEE format, expected f16, f32 or f64 at line 2: pre {}"
# The infinities of bfloat are 0x7f80 and 0xff80. With the class of IEEE half, the first pair had a wrong counterexample.
INFINITY = ("%m:_(i16) = G_CONSTANT i16 32767\n%a:_(i16) = G_AND %b, %m\n%c:_(i16) = G_CONSTANT i16 32640\n"
            "%r:_(i1) = G_ICMP intpred(eq), %a(i16), %c")


def Block(body, *verdict):
    """The complete block of the two functions, without the usual inputs and results."""
    return (body, body, None, *verdict)


def pointer(space):
    """The high word of an address that goes through a pointer of one address space."""
    return (f"%w:_(i64) = G_MERGE_VALUES %x(i32), %y(i32)\n%p:_(p{space}) = G_INTTOPTR %w(i64)\n"
            f"%v:_(i64) = G_PTRTOINT %p(p{space})\n%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %v(i64)")


def compare(pred, left, value):
    """The i1 result of a comparison of a register with a constant."""
    return BYTE.format(value) + f"%r:_(i1) = G_ICMP intpred({pred}), {left}(i8), %c"


SPACE = "pointer of address space {} in a virtual interface"
ZERO = "%b:_(i32) = G_CONSTANT i32 0"
LANES = ("%l:_(<2 x i32>) = G_BUILD_VECTOR %x(i32), %y(i32)\n%p:_(<2 x p3>) = G_INTTOPTR %l(<2 x i32>)\n"
         "%v:_(<2 x i32>) = G_PTRTOINT %p(<2 x p3>)\n%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %v(<2 x i32>)",
         "", ("%b", "%y"), U, SPACE.format(3))
# Name: old body, new body, results, forward status, reverse status or reason.
# The files xor, weak, add-zero, drop-nuw, add-nuw and knownbits in examples/ state the same rules as the pairs
# with these names (knownbits: "mask"). "gmir verify --equiv" gives them the same statuses.
XOR = ("%r:_(i8) = G_XOR %x, %y", "", ("%r", "%x"))
GROUPS = {
    "bytes": ("inputs %x:_(i8), %y:_(i8)\nret i8", {
        "add_zero": (BYTE.format(0) + "%r:_(i8) = G_ADD %x, %c", "", ("%r", "%x"), P, P),
        "drop_nuw": (ADD.format("nuw "), ADD.format(""), "%r", P, R),
        "add_nuw": (ADD.format(""), ADD.format("nuw "), "%r", R, P),
        "no_fact": (*XOR, R, R),
        "same": ("%r:_(i8) = G_XOR %x, %y", "%r:_(i8) = G_XOR %x, %y", "%r", P, P),
        # The divisor is an input. A new division must not trap on an old success.
        "quotient": (BYTE.format(0) + "%q:_(i8) = G_UDIV %x, %y\n%r:_(i8) = G_ADD %q, %c", QUOTIENT, "%r", P, P),
        "signed_quotient": (QUOTIENT, "%r:_(i8) = G_SDIV %x, %y", "%r", R, R),
        "new_trap": ("", QUOTIENT, ("%x", "%x"), R, P),
    }),
    # This group runs with --forward.
    "forward": ("inputs %x:_(i8), %y:_(i8)\nret i8", {
        "add_nuw": (ADD.format(""), ADD.format("nuw "), "%r", R, None),
        "freeze": ("%r:_(i8) = G_ADD %x, %y", "%s:_(i8) = G_ADD %x, %y\n%r:_(i8) = G_FREEZE %s", "%r", P, None),
        "wrong_freeze": ("%r:_(i8) = G_ADD %x, %y", "%s:_(i8) = G_SUB %x, %y\n%r:_(i8) = G_FREEZE %s", "%r", R, None),
    }),
    "xor": ("inputs %x:_(i8), %y:_(i8)\npre zero(%y)\nret i8", {
        # A poison %y satisfies the fact on its bits. The old side then has a poison result only in reverse.
        "xor": (*XOR, P, R),
        "wrong": ("%r:_(i8) = G_SUB %y, %x", "", ("%r", "%x"), R, R),
        "choice": ("%r:_(i8) = G_FREEZE %x", "%r:_(i8) = G_FREEZE %y", "%r", U, "entry facts with a nondeterministic operation"),
    }),
    # The first function makes no check of the facts, so the other functions share the first one. Runs with --forward.
    "shared_facts": ("inputs %x:_(i8), %y:_(i8)\npre zero(%y)\nret i8", {
        "wrong": (ADD.format(""), "", ("%r", "%x"), R, None),
        "xor": (*XOR, P, None),
        "add": ("%r:_(i8) = G_ADD %x, %y", "", ("%r", "%x"), P, None),
        "or": ("%r:_(i8) = G_OR %x, %y", "", ("%r", "%x"), P, None),
        "sub": ("%r:_(i8) = G_SUB %x, %y", "", ("%r", "%x"), P, None),
    }),
    "weak": ("inputs %x:_(i8), %y:_(i8)\npre required(%y, 0xfe)\nret i8", {"weak": (*XOR, R, R)}),
    "knownbits": ("inputs %x:_(i8)\npre %x KnownBits:01??10??\nret i8", {
        "mask": (BYTE.format(-52) + "%r:_(i8) = G_AND %x, %c", "%r:_(i8) = G_CONSTANT i8 72", "%r", P, R),
        "wrong_mask": (BYTE.format(-52) + "%r:_(i8) = G_AND %x, %c", "%r:_(i8) = G_CONSTANT i8 73", "%r", R, R),
    }),
    # Only a poison input separates a constant from a comparison of equal values.
    "poison": ("inputs %x:_(i8)\nret i1", {"same": (ONE, SAME, "%r", R, P)}),
    "defined": ("inputs %x:_(i8)\npre defined(%x)\nret i1", {"same": (ONE, SAME, "%r", P, P)}),
    "lanes": ("inputs %x:_(<2 x i16>), %y:_(<2 x i16>)\nret <2 x i16>, <2 x i16>", {
        "commute": ("%r:_(<2 x i16>) = G_ADD %x, %y", "%r:_(<2 x i16>) = G_ADD %y, %x", "%r, %y", P, P),
        "swapped": ("", "", ("%x, %y", "%y, %x"), R, R),
    }),
    # Each lane of the second input has the fact, and no lane of the first input.
    "vector": ("inputs %x:_(<2 x i16>), %y:_(<2 x i16>)\npre zero(%y)\nret <2 x i16>", {
        "second": ("%r:_(<2 x i16>) = G_XOR %x, %y", "", ("%r", "%x"), P, R),
        "first": ("%r:_(<2 x i16>) = G_XOR %x, %y", "", ("%r", "%y"), R, R),
    }),
    "float": ("inputs %x:_(f32), %y:_(f32)\nret f32", {
        "subtract": (SUBTRACT, "%n:_(f32) = G_FNEG %y\n%r:_(f32) = nnan ninf nsz G_FADD %x, %n", "%r", P, P),
        "missing_neg": (SUBTRACT, "%r:_(f32) = nnan ninf nsz G_FADD %x, %y", "%r", R, R),
    }),
    # Each function states one fact as a comparison with a known result.
    # A counterexample can have a new side that traps, and a value of more than 64 bits. No tactic proves the removal
    # of a trap from a program with choices.
    "ends": ("inputs %x:_(f32), %a:_(i8), %b:_(i8), %w:_(i128)\nret f32, i8, i128", {
        "trap": (ROOT, ROOT + "\n" + BYTE.format(0) + "%q:_(i8) = G_UDIV %a, %b\n%z:_(i8) = G_AND %q, %c\n"
                 "%r:_(i8) = G_OR %a, %z", ("%s, %a, %w", "%s, %r, %w"), R, N),
        "wide": (ROOT, ROOT + f"\n%k:_(i128) = G_CONSTANT i128 {2**127 - 1}\n%r:_(i128) = G_AND %w, %k",
                 ("%s, %a, %w", "%s, %a, %r"), R, R),
    }),
    "order": ("inputs %a:_(i8), %b:_(i8), %d:_(i8), %e:_(i8)\n"
              "pre nonzero(%a)\npre urange(%b, 3, 9)\npre srange(%d, -3, 5)\npre ult(%a, %e)\nret i1", {
        "nonzero": (compare("ne", "%a", 0), ONE, "%r", P, R),
        "srange": (compare("slt", "%d", 6), ONE, "%r", P, R),
        # The rewrite path has no proof for these facts either. The reverse direction needs no fact.
        "urange": (compare("ult", "%b", 10), ONE, "%r", N, R),
        "ult": ("%r:_(i1) = G_ICMP intpred(ult), %a(i8), %e", ONE, "%r", N, R),
    }),
    "bits": ("inputs %a:_(i8), %b:_(i8), %d:_(i8), %e:_(f32)\n"
             "pre signbit(%a, 1)\npre align(%b, 8)\npre ones(%d)\npre fpclasses(%e, 3)\nret i1", {
        "signbit": (compare("slt", "%a", 0), ONE, "%r", P, R),
        "align": ("%u:_(i8) = G_CONSTANT i8 7\n%w:_(i8) = G_AND %b, %u\n" + compare("eq", "%w", 0), ONE, "%r", P, R),
        "ones": (compare("eq", "%d", -1), ONE, "%r", P, R),
        "fpclasses": ("%r:_(i1) = G_IS_FPCLASS %e(f32), 3", ONE, "%r", N, R),
    }),
    # The witness of the wrong bound satisfies every kind of fact.
    "facts": ("inputs %a:_(i8), %b:_(i8), %d:_(i8), %e:_(i8), %f:_(i8), %g:_(i8), %h:_(i8), %i:_(i8), %j:_(i8), "
              "%k:_(i8), %l:_(i8), %m:_(i8), %n:_(i8), %o:_(i8), %p:_(f32)\n" + "".join(f"pre {fact}\n" for fact in FACTS) +
              "ret i1", {"wrong": (compare("ult", "%e", 5), ONE, "%r", R, R)}),
    "gaps": ("inputs %x:_(i32), %p:_(p0)\nret i32", {
        "live_out": ("$w0 = COPY %x(i32)", "$w0 = COPY %x(i32)", "%x", U, "physical register in a virtual interface: COPY"),
        "live_in": ("liveins: $w0\n%r:_(i32) = COPY $w0", "", ("%r", "%x"), U, "physical live-in in a virtual interface"),
        "load": ("%r:_(i32) = G_LOAD %p(p0) :: (load (i32))", "", ("%r", "%x"), U, "a virtual interface does not observe memory: G_LOAD"),
        "store": ("G_STORE %x(i32), %p(p0) :: (store (i32))", "", "%x", U, "a virtual interface does not observe memory: G_STORE"),
        "trap": ("G_TRAP", "", "%x", U, "a virtual interface does not observe effects: G_TRAP"),
        # The preservation claim of an ordinary function has no place for the facts of an interface.
        "opaque": ("%f:_(f32) = G_BITCAST %x\n%s:_(f32) = G_FSIN %f\n%r:_(i32) = G_BITCAST %s",) * 2
                  + ("%r", U, "unsupported G_FSIN"),
        "target": ("%r:gpr32 = MOVi32imm 1", "", "%x", U, "register class or bank in a virtual interface"),
        "wide_condition": ("%r:_(i32) = G_ICMP intpred(eq), %x(i32), %x", "", ("%r", "%x"), U,
                           "G_ICMP needs a target convention for a condition that is not i1"),
        "result_type": ("%r:_(i64) = G_ZEXT %x", "", ("%r", "%x"), U, "expected a final FAKE_USE with the declared results"),
        "result_count": ("", "", "%x, %x", U, "expected a final FAKE_USE with the declared results"),
        "second_use": ("FAKE_USE %x", "FAKE_USE %x", "%x", U, "unsupported FAKE_USE in a virtual interface"),
        "late_use": Block("%x:_(i32) = G_IMPLICIT_DEF\n%p:_(p0) = G_IMPLICIT_DEF\nFAKE_USE %x\n%r:_(i32) = COPY %x", U,
                          "unsupported FAKE_USE in a virtual interface"),
        "missing_input": Block("%x:_(i32) = G_IMPLICIT_DEF\n%r:_(i32) = COPY %x\nFAKE_USE %r", U,
                               "expected G_IMPLICIT_DEF for input 1 with type p0"),
        "input_type": Block("%x:_(i32) = G_IMPLICIT_DEF\n%q:_(i32) = G_IMPLICIT_DEF\nFAKE_USE %x", U,
                            "expected G_IMPLICIT_DEF for input 1 with type p0"),
        "blocks": Block("%x:_(i32) = G_IMPLICIT_DEF\n%p:_(p0) = G_IMPLICIT_DEF\nG_BR %bb.1\n\nbb.1:\nFAKE_USE %x", U,
                        "a virtual interface requires a single block"),
        "call": ("INLINEASM &nop, 1 /* sideeffect attdialect */", "", "%x", U, "unsupported INLINEASM in a virtual interface"),
    }),
    # The facts apply by position, so a register with the name of another input is an error.
    "names": ("inputs %x:_(i8), %y:_(i8)\npre zero(%y)\nret i8", {
        "swapped": Block("%y:_(i8) = G_IMPLICIT_DEF\n%x:_(i8) = G_IMPLICIT_DEF\nFAKE_USE %x", U,
                         "input 0 is %x in the interface and %y in the function"),
        "renamed": Block("%0:_(i8) = G_IMPLICIT_DEF\n%b:_(i8) = G_IMPLICIT_DEF\n%2:_(i8) = G_XOR %0, %b\nFAKE_USE %2", P, P),
        # This register is not an input. Its value is arbitrary in each function.
        "undefined": ("%u:_(i8) = G_IMPLICIT_DEF\n%r:_(i8) = G_AND %u, %y", "", ("%r", "%y"), U,
                      "entry facts with a nondeterministic operation"),
    }),
    # Only the AMDGPU parser knows these opcodes. The other function keeps its answer.
    "amdgpu": ("inputs %x:_(i32), %y:_(i32), %z:_(i32)\nret i32", {
        "generic": ("%r:_(i32) = G_ADD %x, %y", "%r:_(i32) = G_ADD %y, %x", "%r", P, P),
        "scan": ("%r:_(i32) = G_CTLZ %x(i32)", "%k:_(i32) = G_CONSTANT i32 32\n%n:_(i32) = G_AMDGPU_FFBH_U32 %x(i32)\n"
                 "%r:_(i32) = G_UMIN %n, %k", "%r", P, P),
        "scan_zero": ("%r:_(i32) = G_CTTZ %x(i32)", "%r:_(i32) = G_AMDGPU_FFBL_B32 %x(i32)", "%r", R, R),
        "minimum": ("%t:_(i32) = G_SMIN %y, %z\n%r:_(i32) = G_SMIN %x, %t", "%r:_(i32) = G_AMDGPU_SMIN3 %x, %y, %z", "%r", P, P),
        "maximum_sign": ("%r:_(i32) = G_AMDGPU_SMAX3 %x, %y, %z", "%r:_(i32) = G_AMDGPU_UMAX3 %x, %y, %z", "%r", R, R),
        "median": ("%r:_(i32) = G_AMDGPU_UMED3 %x, %y, %z", "%r:_(i32) = G_AMDGPU_UMED3 %z, %x, %y", "%r", P, P),
        "byte": ("%m:_(i32) = G_CONSTANT i32 255\n%b:_(i32) = G_AND %x, %m\n%f:_(f32) = G_UITOFP %b(i32)\n"
                 "%r:_(i32) = G_BITCAST %f", "%f:_(f32) = G_AMDGPU_CVT_F32_UBYTE0 %x\n%r:_(i32) = G_BITCAST %f", "%r", P, P),
        "byte_next": ("%r:_(i32) = G_AMDGPU_CVT_F32_UBYTE0 %x", "%r:_(i32) = G_AMDGPU_CVT_F32_UBYTE1 %x", "%r", R, R),
        # The clamp depends on the mode of a target.
        "clamp": ("%f:_(f32) = G_BITCAST %x\n%c:_(f32) = G_AMDGPU_CLAMP %f\n%r:_(i32) = G_BITCAST %c", "", ("%r", "%x"), U,
                  "unsupported G_AMDGPU_CLAMP in a virtual interface"),
    }),
    "pointer": ("inputs %x:_(i32), %p:_(p0)\npre align(%p, 8)\nret p0", {"same": ("", "", "%p", P, P)}),
    # Only a target gives a width to a pointer of a different address space.
    "spaces": ("inputs %x:_(i32), %y:_(i32)\nret i32", {
        "ptr0_wide": (pointer(0), "", ("%b", "%y"), P, R),
        "ptr0_zero": (pointer(0), ZERO, "%b", R, R),
        "ptr1_wide": (pointer(1), "", ("%b", "%y"), U, SPACE.format(1)),
        "ptr3_zero": (pointer(3), ZERO, "%b", U, SPACE.format(3)),
        "ptr5_wide": (pointer(5), "", ("%b", "%y"), U, SPACE.format(5)),
        "ptr270_zero": (pointer(270), ZERO, "%b", U, SPACE.format(270)),
        "new_side": ("", pointer(270), ("%y", "%b"), U, SPACE.format(270)),
        "ptr3_lanes": LANES,
    }),
    "class_bfloat": ("inputs %x:_(bf16)\npre fpclasses(%x, 516)\nret i1", {
        "infinity": ("%b:_(i16) = G_BITCAST %x\n" + INFINITY, ONE, "%r", U, NO_FORMAT.format("bf16", "fpclasses(%x, 516)"))}),
    "class_untyped": ("inputs %x:_(s16)\npre %x FPClasses:(inf)\nret i1", {
        "infinity": ("%b:_(i16) = G_BITCAST %x\n" + INFINITY, ONE, "%r", U, NO_FORMAT.format("s16", "%x FPClasses:(inf)"))}),
    "class_test": ("inputs %x:_(bf16)\nret i1", {
        "infinity": ("%r:_(i1) = G_IS_FPCLASS %x(bf16), 516", ONE, "%r", U, "unsupported G_IS_FPCLASS on bf16")}),
    "payload": ("inputs %x:_(bf16), %y:_(bf16)\npre quietpayload(%x, %y)\nret bf16", {
        "same": ("", "", "%x", U, "unsupported entry fact quietpayload")}),
}


# Each function of the first group is generic. The second group has the same functions, but LLVM reads its files as
# AMDGPU code because of the two other functions. The target of the parser cannot change an answer.
def intrinsic(name, opcode="G_INTRINSIC", rest=""):
    return f"%r:_(i32) = {opcode} intrinsic(@llvm.amdgcn.{name}){rest}"


COMMUTE = ("%r:_(i32) = G_ADD %x, %y", "%r:_(i32) = G_ADD %y, %x", "%r", P, None)
GENERIC = {
    "add": COMMUTE,
    "flag": ("%r:_(i32) = nsw G_ADD %x, %y", "%r:_(i32) = nuw G_ADD %x, %y", "%r", R, None),
    "divide": ("%r:_(i32) = G_UDIV %x, %y", "%r:_(i32) = G_SDIV %x, %y", "%r", R, None),
    "ptr0_wide": (pointer(0), "", ("%b", "%y"), P, None),
    "ptr0_zero": (pointer(0), ZERO, "%b", R, None),
    "ptr0_add": ("%p:_(p0) = G_INTTOPTR %x(i32)\n%o:_(i64) = G_SEXT %y(i32)\n%q:_(p0) = G_PTR_ADD %p, %o(i64)\n"
                 "%r:_(i32) = G_PTRTOINT %q(p0)", "%r:_(i32) = G_ADD %x, %y", "%r", P, None),
    "ptr3_zero": (pointer(3), ZERO, "%b", U, SPACE.format(3)),
    "ptr5_wide": (pointer(5), "", ("%b", "%y"), U, SPACE.format(5)),
    "ptr270_zero": (pointer(270), ZERO, "%b", U, SPACE.format(270)),
    "ptr3_lanes": LANES,
    "lanes": ("%v:_(<2 x i16>) = G_BITCAST %x\n%a:_(i16), %b:_(i16) = G_UNMERGE_VALUES %v(<2 x i16>)\n%r:_(i32) = G_ZEXT %a(i16)",
              "%m:_(i32) = G_CONSTANT i32 65535\n%r:_(i32) = G_AND %x, %m", "%r", P, None),
    "canonical": ("%f:_(f32) = G_BITCAST %x\n%g:_(f32) = G_FCANONICALIZE %f\n%r:_(i32) = G_BITCAST %g", "", ("%r", "%x"), R, None),
    "minimum": ("%f:_(f32) = G_BITCAST %x\n%g:_(f32) = G_FMINNUM_IEEE %f, %f\n%r:_(i32) = G_BITCAST %g", "", ("%r", "%x"), U,
                "requires scalar FP bounds with preserved denormals"),
    "convert": ("%f:_(f32) = G_UITOFP %x(i32)\n%r:_(i32) = G_BITCAST %f",
                "%f:_(f32) = G_SITOFP %x(i32)\n%r:_(i32) = G_BITCAST %f", "%r", R, None),
    "freeze": ("%r:_(i32) = COPY %x", "%r:_(i32) = G_FREEZE %x", "%r", P, None),
    "undefined": ("%u:_(i32) = G_IMPLICIT_DEF\n%r:_(i32) = G_AND %u, %x", ZERO.replace("%b", "%r"), "%r", P, None),
    # An operation that reads a fact of the target.
    "local_size": (intrinsic("groupstaticsize"), ZERO.replace("%b", "%r"), "%r", U, "non-register"),
    "work_item": (intrinsic("workitem.id.x"), ZERO.replace("%b", "%r"), "%r", U, "non-register"),
    "first_lane": (intrinsic("readfirstlane", "G_INTRINSIC_CONVERGENT", ", %x(i32)"), "", ("%r", "%x"), U,
                   "a virtual interface does not observe effects: G_INTRINSIC_CONVERGENT"),
}
GROUPS["generic"] = "inputs %x:_(i32), %y:_(i32)\nret i32", GENERIC
GROUPS["parser"] = GROUPS["generic"][0], GENERIC | {
    "named_G_AMDGPU_": COMMUTE,
    "opcode": ("%t:_(i32) = G_UMIN %x, %y\n%r:_(i32) = G_UMIN %t, %x", "%r:_(i32) = G_AMDGPU_UMIN3 %x, %y, %x", "%r", P, None),
}


def same_answers():
    """Compare the complete rows and claims of the two groups."""
    rows, claims = [], []
    for name in ("generic", "parser"):
        found = json.loads(Path(f"interface-{name}/report.json").read_text())["runs"][0]["functions"]
        claims.append({key: Path(f"interface-{name}", row["claim"]).read_text() for key, row in found.items() if "claim" in row})
        rows.append(found)
    for key, row in rows[0].items():
        for field in ("index", "claim"):
            row.pop(field, None)
            rows[1][key].pop(field, None)
        assert row == rows[1][key], (key, row, rows[1][key])
        assert claims[0].get(key) == claims[1].get(key), key


def command(name, output=None):
    """Write the files of one group and give the arguments of its check."""
    interface, pairs = GROUPS[name]
    names = [entry.strip() for entry in interface.split("\n")[0].removeprefix("inputs ").split(", ")]
    paths = [Path(f"interface-{name}-{side}.mir") for side in ("old", "new")]
    for side, path in enumerate(paths):
        text = ""
        for function, (old, new, results, _, _) in pairs.items():
            shown = results[side] if isinstance(results, tuple) else results
            lines = (old, new)[side].split("\n")
            if shown:
                lines = [f"{entry} = G_IMPLICIT_DEF" for entry in names] + [*lines, f"FAKE_USE {shown}"]
            lines.sort(key=lambda line: not line.startswith("liveins"))
            text += f"---\nname: {function}\nbody: |\n  bb.0:\n" + "".join(f"    {line}\n" for line in lines if line) + "...\n"
        path.write_text(text)
    limits = Path(f"interface-{name}.txt")
    limits.write_text(interface + "\n")
    return [gm, "diff", *map(str, paths), "--interface", str(limits), "--strict-ci",
            "--output", output or f"interface-{name}",
            *(["--forward"] if name in ("forward", "shared_facts", "generic", "parser") else [])]


def check(name, result):
    """Compare each verdict of one group with the expected statuses."""
    _, pairs = GROUPS[name]
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert set(rows) == set(pairs), rows
    statuses = set()
    for function, (_, _, _, forward, reverse) in pairs.items():
        row = rows[function]
        if forward == U:
            statuses.add(U)
            assert row["status"] == U and row["reason"] == reverse, (name, function, row)
            continue
        both = R if R in (forward, reverse) else N if N in (forward, reverse) else P
        statuses.add(both)
        found = (row["status"], row.get("forwardStatus", forward), row.get("reverse", {}).get("status"))
        assert found == (both, forward, reverse), (name, function, row)
        assert row["interface"]["results"], (name, function, row)
        for verdict, status in ((row, forward), (row.get("reverse"), reverse)):
            if status not in (P, R):
                continue
            assert verdict["scope"] == "Function", (name, function, row)
            claim = Path(f"interface-{name}", verdict["claim"]).read_text()
            # A rule states the entry facts. A choice program states the claim on every entry.
            stated = ("RefinesOn afterP rewrite.guard.Entry" in claim, "EntryContract" in claim)
            assert stated == ("theorem meaning" in claim, False), (name, function)
            if name == "facts":
                assert all(f'["{fact.split("(")[0]}",' in claim for fact in FACTS), claim
    code = 4 if R in statuses else 6 if P in statuses and statuses != {P} else CODES[max(statuses, key=[P, U, N].index)]
    assert result.returncode == code, (name, result.returncode)


def serial(name, result):
    """One job gives the same exit code, rows and evidence as the default number of jobs."""
    found = subprocess.run(command(name, f"interface-{name}-serial"), stdout=subprocess.PIPE, env=dict(os.environ, GMIR_JOBS="1"))
    assert found.returncode == result.returncode, (name, found.returncode)
    rows, files = [], []
    for output, text in ((f"interface-{name}", result.stdout), (f"interface-{name}-serial", found.stdout)):
        rows.append(json.loads(text)["runs"][0]["functions"])
        # The captures contain the path of a temporary directory, and these files contain digests of the captures.
        files.append({path.name: path.read_bytes() for path in Path(output).iterdir()
                      if path.name not in ("input.run", "right.run", "machine.json", "report.json")})
    assert rows[0] == rows[1], (name, rows)
    assert files[0] == files[1], (name, [file for file in files[0].keys() | files[1].keys() if files[0].get(file) != files[1].get(file)])


if __name__ == "__main__":
    if sys.argv[1] == "prove":
        for name in GROUPS:
            result = subprocess.run(command(name), stdout=subprocess.PIPE)
            check(name, result)
            # Only the functions of an interface without facts have workers.
            if name in ("bytes", "shared_facts"):
                serial(name, result)
        same_answers()
    else:
        for name in ("bytes", "facts", "amdgpu"):
            result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", f"interface-{name}"]))
            assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1, result
        # The facts are part of the statement, so evidence with a different fact is not valid.
        shutil.copytree("interface-xor", "interface-forged")
        path = Path("interface-forged/request.json")
        text = path.read_text()
        assert text.count("zero(%y)") == 1, text
        path.write_text(text.replace("zero(%y)", "zero(%x)"))
        result = subprocess.run([gm, "replay", "--strict", "--evidence", "interface-forged"], stderr=subprocess.PIPE, text=True)
        assert result.returncode == 2 and "REPLAY" in result.stderr, result
        # The binding states the fixed target values. Evidence with a different value or without them is not valid, also with correct digests.
        for change, reason in ((lambda fixed: fixed["facts"].update(cpu="generic"), "has other fixed target values"),
                               (lambda fixed: fixed.clear(), "has other fixed target values"),
                               (None, "does not have the fixed target values")):
            shutil.rmtree("interface-target", ignore_errors=True)
            shutil.copytree("interface-xor", "interface-target")
            path, report = Path("interface-target/binding-0.json"), Path("interface-target/report.json")
            before = path.read_text().removesuffix("\n")
            binding = json.loads(before)
            if change:
                change(binding["interfaceTarget"])
            else:
                del binding["interfaceTarget"]
            after = json.dumps(binding, separators=(",", ":"), ensure_ascii=False)
            path.write_text(after + "\n")
            digests = [hashlib.sha256(text.encode()).hexdigest() for text in (before, after)]
            assert digests[0] in report.read_text(), digests
            report.write_text(report.read_text().replace(*digests))
            result = subprocess.run([gm, "replay", "--strict", "--evidence", "interface-target"], stderr=subprocess.PIPE, text=True)
            assert result.returncode == 2 and reason in result.stderr, result
