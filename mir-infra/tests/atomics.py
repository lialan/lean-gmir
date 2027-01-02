"""Check the claims about atomic accesses in the model with one thread, with fixed function pairs."""
import json
import os
import re
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
gm = ".lake/build/bin/gmir"
os.environ["GMIR_LLC"] = str(root / ".build/llvm/out/bin/llc")

HEAD = '''--- |
  target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-n32:64-S32-A5-G1"
  target triple = "amdgcn-amd-amdhsa"
'''
TAIL = '''  attributes #0 = { "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }
  !tags = !{!0, !1}
  !0 = !{!"amdgpu-synchronize-as", !"local"}
  !1 = !{!2}
  !2 = distinct !{!2, !3}
  !3 = distinct !{!3}
...
'''
ENTRY = ["%p:_(p1) = COPY $vgpr0_vgpr1", "%q:_(p1) = COPY $vgpr2_vgpr3", "%x:_(i32) = COPY $vgpr4", "%y:_(i32) = COPY $vgpr5",
         "%f:_(f32) = COPY $vgpr6"]


def body(lines, outputs):
    """The function reads only the inputs that it uses. An output has the type i32, or the type after its name."""
    copies = [f"$vgpr{16 + i} = COPY %{o.partition(':')[0]}({o.partition(':')[2] or 'i32'})" for i, o in enumerate(outputs)]
    end = ", ".join(["S_ENDPGM 0", *(f"implicit $vgpr{16 + i}" for i in range(len(outputs)))])
    used = set(re.findall(r"%(\w+)", " ".join([*lines, *copies])))
    entry = [line for line in ENTRY if line[1:line.index(":")] in used]
    return ["bb.0:", "liveins: " + ", ".join(f"$vgpr{i}" for i in range(7)), *entry, *lines, *copies, end]


SCALAR = ["%p:_(p1) = COPY $sgpr0_sgpr1", "%q:_(p1) = COPY $sgpr2_sgpr3", "%l:_(p3) = COPY $sgpr6", "%f:_(p0) = COPY $sgpr8_sgpr9",
          "%x:_(i32) = COPY $sgpr4", "%y:_(i32) = COPY $sgpr5", "%k:_(i32) = COPY $sgpr1"]


def scalar(lines, end=()):
    """Each input is in an SGPR. Without `end` the block has no terminator, and the last memory is the only result."""
    used = set(re.findall(r"%(\w+)", " ".join([*lines, *end])))
    return ["bb.0:", "liveins: " + ", ".join(f"$sgpr{i}" for i in range(10)),
            *(line for line in SCALAR if line[1:line.index(":")] in used), *lines, *end]


def module(cases, side):
    """The cases of one file have one target. An AArch64 body has its own return."""
    arm = any("RET_ReallyLR" in line for case in cases.values() for line in case[side])
    head, tail = ('--- |\n  target triple = "aarch64-linux-gnu"\n', "...\n") if arm else (HEAD, TAIL)
    # A memory operand can have the name of an argument only if the function has this argument.
    arguments = {name: "ptr addrspace(1) %a, ptr addrspace(1) %b, ptr addrspace(1) %0" if name.startswith("object") else "" for name in cases}
    names = "".join(f"  define void @{name}({arguments[name]}) {'' if arm else '#0 '}{{\n    unreachable\n  }}\n" for name in cases)
    functions = "".join(f"---\nname: {name}\ntracksRegLiveness: true\nbody: |\n" +
                        "".join(("  " if line.startswith("bb.") else "    ") + line + "\n" for line in case[side]) + "...\n"
                        for name, case in cases.items())
    return head + names + tail + functions


def compare(directory, cases, code, *options):
    paths = []
    for side in range(2):
        path = Path(f"{directory}-{side}.mir")
        path.write_text(module(cases, side))
        paths.append(path)
    result = subprocess.run([gm, "diff", *paths, *options, "--strict-ci", "--no-cache", "--output", directory],
                            capture_output=True, text=True)
    assert result.returncode == code, (result.returncode, result.stdout, result.stderr)
    run, = json.loads(result.stdout)["runs"]
    rows = run["functions"]
    assert rows.keys() == cases.keys(), rows.keys()
    for name, (_, _, status, detail) in cases.items():
        row = rows[name]
        assert row["status"] == status, (name, row)
        if status in ("PROVED", "REFUTED"):
            # Each verdict shows the model and the accesses that it depends on.
            assert row["atomics"]["model"] == "one thread: load, operation, store" and row["atomics"]["accesses"], (name, row)
            assert row["theorem"] == "programVerified" and ("witness" in row) == (status == "REFUTED"), (name, row)
            # A result with a cmpxchg also states the assumption about an undefined byte.
            assert ("cmpxchg" in row["atomics"]) == any(a.startswith("cmpxchg ") for a in row["atomics"]["accesses"]), (name, row)
            assert row["atomics"].get("open", []) == ([detail] if detail else []), (name, row)
        else:
            assert detail in row["reason"] and "witness" not in row and "claim" not in row, (name, row)


def pair(old, new, outputs=("r",), status="PROVED", detail=""):
    """`detail` is the operation with a written value that is not known, or a part of the reason."""
    return body(old, outputs), body(new, outputs), status, detail


def update(op, arg="x", ty="i32", order="monotonic", pointer="p", result="r", size=32, more="", flags=""):
    return (f"%{result}:_({ty}) = G_ATOMICRMW_{op} %{pointer}(p1), %{arg}{more} :: "
            f"({flags}load store {order} (s{size}), addrspace 1)")


def cmpxchg(success=False, compare="x", new="y", order="acq_rel monotonic", ty="i32", size=32):
    results = f"%r:_({ty}), %s:_(i1)" if success else f"%r:_({ty})"
    return (f"{results} = G_ATOMIC_CMPXCHG{'_WITH_SUCCESS' if success else ''} %p(p1), %{compare}, %{new} :: "
            f"(load store {order} (s{size}), addrspace 1)")


def on(line, name):
    """The memory operand has the name of an IR object."""
    return line.replace("), addrspace", f") {'into' if 'G_STORE' in line else 'on'} %ir.{name}, addrspace")


LOAD, STORE = "%r:_(i32) = G_LOAD %p(p1) :: (load acquire (s32), addrspace 1)", "G_STORE %x(i32), %p(p1) :: (store release (s32), addrspace 1)"
PLAIN = "G_STORE %y(i32), %q(p1) :: (store (s32), addrspace 1)"
DEAD = "%dead:_(i32) = G_ADD %x, %x"
FLAG = "%z:_(i32) = G_ZEXT %s(i1)"
SMALL = ["%a:_(i8) = G_TRUNC %x(i32)", "%b:_(i8) = G_TRUNC %y(i32)"]
OLD = "%z:_(i32) = G_ZEXT %r(i8)"
WIDE = ["%c:_(i32) = G_ANYEXT %a(i8)", "%d:_(i32) = G_ANYEXT %b(i8)"]
LOW = ["%t:_(i8) = G_TRUNC %r(i32)", "%z:_(i32) = G_ZEXT %t(i8)"]
HALF, LONG = "%h:_(i16) = G_TRUNC %x(i32)", "%l:_(i64) = G_ZEXT %x(i32)"
MASK = "%m:_(i32) = G_CONSTANT i32 255"


def half(ty):
    """The memory type is s16 for each `ty`."""
    return [HALF, f"%v:_({ty}) = G_BITCAST %h(i16)", update("FADD", "v", ty, size=16), f"%u:_(i16) = G_BITCAST %r({ty})",
            "%z:_(i32) = G_ZEXT %u(i16)"]


INTEGER = "XCHG ADD SUB AND NAND OR XOR MAX MIN UMAX UMIN UINC_WRAP UDEC_WRAP USUB_COND USUB_SAT".split()
FLOAT = "FADD FSUB FMAX FMIN FMAXIMUM FMINIMUM FMAXIMUMNUM FMINIMUMNUM".split()

EQUAL = {
    "cmpxchg": pair([cmpxchg(), DEAD], [cmpxchg()]),
    "cmpxchg_flag": pair([cmpxchg(True), FLAG, DEAD], [cmpxchg(True), FLAG], ["r", "z"]),
    "cmpxchg_lowered": pair([cmpxchg(True), FLAG], [cmpxchg(), "%s:_(i1) = G_ICMP intpred(eq), %r(i32), %x", FLAG], ["r", "z"]),
    "cmpxchg_widened": pair([*SMALL, cmpxchg(compare="a", new="b", ty="i8", size=8), OLD],
                            [*SMALL, *WIDE, cmpxchg(compare="c", new="d", size=8), *LOW], ["z"]),
    **{op.lower(): pair([update(op), DEAD], [update(op)]) for op in INTEGER},
    "sub_lowered": pair([update("SUB")], ["%zero:_(i32) = G_CONSTANT i32 0", "%n:_(i32) = G_SUB %zero, %x", update("ADD", "n")]),
    "sub_constant": pair(["%k:_(i32) = G_CONSTANT i32 7", update("SUB", "k")], ["%k:_(i32) = G_CONSTANT i32 -7", update("ADD", "k")]),
    "add_widened": pair([*SMALL, update("ADD", "a", "i8", size=8), OLD], [*SMALL, WIDE[0], update("ADD", "c", size=8), *LOW], ["z"]),
    "add_masked": pair([*SMALL, update("ADD", "a", "i8", size=8), OLD],
                       [*SMALL, WIDE[0], update("ADD", "c", size=8), MASK, "%z:_(i32) = G_AND %r, %m"], ["z"]),
    "min_signed": pair([*SMALL, update("MIN", "a", "i8", size=8), "%z:_(i32) = G_SEXT %r(i8)"],
                       [*SMALL, "%c:_(i32) = G_SEXT %a(i8)", update("MIN", "c", size=8), "%z:_(i32) = G_SEXT_INREG %r, 8"], ["z"]),
    "xchg_widened": pair([*SMALL, update("XCHG", "a", "i8", size=8), OLD], [*SMALL, WIDE[0], update("XCHG", "c", size=8), *LOW], ["z"]),
    **{op.lower(): pair([update(op, "f", "f32"), DEAD], [update(op, "f", "f32")], ["r:f32"], "PROVED",
                       "G_ATOMICRMW_" + op) for op in FLOAT},
    "fadd_half": pair([*half("f16"), DEAD], half("f16"), ["z"], "PROVED", "G_ATOMICRMW_FADD"),
    "object": pair([on(PLAIN, "b"), on(update("ADD"), "a"), DEAD], [on(PLAIN, "b"), on(update("ADD"), "a")]),
    "object_number": pair([on(update("ADD"), "0"), DEAD], [on(update("ADD"), "0")]),
    "load": pair([LOAD, DEAD], [LOAD]),
    "store": pair([STORE, DEAD], [STORE], []),
    "add_i16": pair([HALF, update("ADD", "h", "i16", size=16), "%z:_(i32) = G_ZEXT %r(i16)", DEAD],
                    [HALF, update("ADD", "h", "i16", size=16), "%z:_(i32) = G_ZEXT %r(i16)"], ["z"]),
    "add_i64": pair([LONG, update("ADD", "l", "i64", size=64), "%z:_(i32) = G_TRUNC %r(i64)", DEAD],
                    [LONG, update("ADD", "l", "i64", size=64), "%z:_(i32) = G_TRUNC %r(i64)"], ["z"]),
    "two_updates": pair([update("ADD"), update("OR", "y", pointer="q", result="s"), DEAD],
                        [update("ADD"), update("OR", "y", pointer="q", result="s")], ["r", "s"]),
}


def space(line, pointer):
    """The same access through the local pointer %l or the flat pointer %f."""
    number = {"l": 3, "f": 0}[pointer]
    return line.replace("%p(p1)", f"%{pointer}(p{number})").replace(", addrspace 1", f", addrspace {number}" if number else "")


def packed(new="y", compare="x"):
    """The form of AMDGPULegalizerInfo::legalizeAtomicCmpXChg."""
    return [f"%v:_(<2 x i32>) = G_BUILD_VECTOR %{new}(i32), %{compare}(i32)",
            "%r:_(i32) = G_AMDGPU_ATOMIC_CMPXCHG %p(p1), %v(<2 x i32>) :: (load store acq_rel monotonic (s32), addrspace 1)"]


NEGATED = ["%zero:_(i32) = G_CONSTANT i32 0", "%n:_(i32) = G_SUB %zero, %x", update("ADD", "n")]
SUCCESS = "%s:_(i1) = G_ICMP intpred(eq), %r(i32), %x"
BOTH = ["S_ENDPGM 0, implicit %r(i32), implicit %s(i1)"]
EQUAL |= {
    "scalar_global": (scalar([update("SUB")]), scalar(NEGATED), "PROVED", ""),
    "scalar_local": (scalar([space(update("SUB"), "l")]), scalar([*NEGATED[:2], space(NEGATED[2], "l")]), "PROVED", ""),
    "scalar_flat": (scalar([space(update("SUB"), "f")]), scalar([*NEGATED[:2], space(NEGATED[2], "f")]), "PROVED", ""),
    "packed": (scalar([cmpxchg()]), scalar(packed()), "PROVED", ""),
    "packed_success": (scalar([cmpxchg(True)], BOTH), scalar([*packed(), SUCCESS], BOTH), "PROVED", ""),
    "packed_vgpr": pair([cmpxchg()], packed()),
}
# The usual output of the legalizer of AArch64, for an operation with 8 bits.
ARM_ENTRY = ["bb.0:", "liveins: $x0, $w1, $w2", "%p:_(p0) = COPY $x0", "%x:_(i32) = COPY $w1", "%y:_(i32) = COPY $w2", *SMALL]
ARM_EXIT = ["$w0 = COPY %z(i32)", "RET_ReallyLR implicit $w0"]


def arm(old, new, status="PROVED"):
    return *([*ARM_ENTRY, *(line.replace("%p(p1)", "%p(p0)").replace(", addrspace 1", "") for line in side), *ARM_EXIT] for side in (old, new)), status, ""


ARM = {
    "arm_cmpxchg": arm([cmpxchg(True, "a", "b", "seq_cst seq_cst", "i8", 8), FLAG],
                       ["%c:_(i32) = G_ZEXT %a(i8)", WIDE[1], cmpxchg(False, "c", "d", "seq_cst seq_cst", size=8), MASK,
                        "%l:_(i32) = G_AND %r, %m", "%s:_(i1) = G_ICMP intpred(eq), %l(i32), %c", FLAG]),
    "arm_sub": arm([update("SUB", order="seq_cst", result="z")],
                   ["%zero:_(i32) = G_CONSTANT i32 0", "%n:_(i32) = G_SUB %zero, %x", update("ADD", "n", order="seq_cst", result="z")]),
    "arm_wrong": arm([update("SUB", order="seq_cst", result="z")], [update("ADD", order="seq_cst", result="z")], "REFUTED"),
}
WRONG = {
    "cmpxchg_swapped": pair([cmpxchg()], [cmpxchg(compare="y", new="x")], status="REFUTED"),
    "cmpxchg_inverted": pair([cmpxchg(True), FLAG], [cmpxchg(), "%s:_(i1) = G_ICMP intpred(ne), %r(i32), %x", FLAG], ["r", "z"], "REFUTED"),
    **{f"{a.lower()}_{b.lower()}": pair([update(a)], [update(b)], status="REFUTED") for a, b in (
        ("ADD", "SUB"), ("AND", "NAND"), ("OR", "XOR"), ("MAX", "UMAX"), ("MIN", "UMIN"), ("UINC_WRAP", "ADD"), ("UDEC_WRAP", "SUB"),
        ("USUB_COND", "USUB_SAT"), ("XCHG", "OR"))},
    "result": pair([update("ADD")], [update("ADD", result="o"), "%r:_(i32) = G_ADD %o, %x"], status="REFUTED"),
    "store_value": pair([STORE], [STORE.replace("%x", "%y")], [], "REFUTED"),
    "success_true": pair([cmpxchg(True), FLAG], [cmpxchg(True), "%z:_(i32) = G_CONSTANT i32 1"], ["r", "z"], "REFUTED"),
    "load_address": pair([LOAD], [LOAD.replace("%p", "%q")], status="REFUTED"),
}
OLD_VALUE = ["S_ENDPGM 0, implicit %r(i32)"]
WRONG |= {
    "scalar_operation": (scalar([update("ADD")]), scalar([update("SUB")]), "REFUTED", ""),
    "scalar_pointer": (scalar([update("ADD")]), scalar([update("ADD", pointer="q")]), "REFUTED", ""),
    "scalar_old_value": (scalar([update("ADD")], OLD_VALUE), scalar([update("ADD", result="o"), "%r:_(i32) = G_ADD %o, %x"], OLD_VALUE),
                         "REFUTED", ""),
    "packed_swapped": (scalar([cmpxchg()]), scalar(packed(new="x", compare="y")), "REFUTED", ""),
    "packed_inverted": (scalar([cmpxchg(True)], BOTH), scalar([*packed(), SUCCESS.replace("(eq)", "(ne)")], BOTH), "REFUTED", ""),
}
ACCESSES = ": the order, the number or the attributes of the memory accesses is different"
TWICE = [update("ADD", "one"), update("ADD", "one", result="s")]
ONE = "%one:_(i32) = G_CONSTANT i32 1"
OPEN = {
    "ordering": pair([update("ADD")], [update("ADD", order="acquire")], status="UNKNOWN", detail="G_ATOMICRMW_ADD" + ACCESSES),
    "failure_ordering": pair([cmpxchg()], [cmpxchg(order="acq_rel acquire")], status="UNKNOWN", detail="G_ATOMIC_CMPXCHG" + ACCESSES),
    # The two names are not in the module. Each one gets the same number in its own file.
    "scope": pair([update("ADD", order='syncscope("first") monotonic')], [update("ADD", order='syncscope("second") monotonic')],
                  status="UNKNOWN", detail="G_ATOMICRMW_ADD" + ACCESSES),
    "scope_thread": pair([update("ADD")], [update("ADD", order='syncscope("singlethread") monotonic')], status="UNKNOWN",
                         detail="G_ATOMICRMW_ADD" + ACCESSES),
    # Correct for one thread, but another thread can write between the load and the store.
    "split": pair([update("ADD")], ["%r:_(i32) = G_LOAD %p(p1) :: (load (s32), addrspace 1)", "%n:_(i32) = G_ADD %r, %x",
                                    "G_STORE %n(i32), %p(p1) :: (store (s32), addrspace 1)"], status="UNKNOWN",
                  detail="G_ATOMICRMW_ADD" + ACCESSES),
    "object_changed": pair([on(update("ADD"), "a")], [on(update("ADD"), "b")], status="UNKNOWN", detail="G_ATOMICRMW_ADD" + ACCESSES),
    "object_offset": pair([on(update("ADD"), "a")], [on(update("ADD"), "a + 4")], status="UNKNOWN", detail="G_ATOMICRMW_ADD" + ACCESSES),
    # The claim names each access of the function, also the plain ones.
    "object_plain": pair([on(PLAIN, "a"), update("ADD")], [on(PLAIN, "b"), update("ADD")], status="UNKNOWN",
                         detail="G_ATOMICRMW_ADD" + ACCESSES),
    "tag": pair([update("ADD")], [update("ADD", more=", mmra !0")], status="UNKNOWN", detail="G_ATOMICRMW_ADD" + ACCESSES),
    "removed": pair([update("ADD")], [DEAD], ["x"], "UNKNOWN", "G_ATOMICRMW_ADD" + ACCESSES),
    "duplicated": pair([update("OR")], [update("OR"), update("OR", result="s")], status="UNKNOWN", detail="G_ATOMICRMW_OR" + ACCESSES),
    # Correct for one thread, but another thread can see the value between the two updates.
    "merged": pair([ONE, *TWICE], ["%two:_(i32) = G_CONSTANT i32 2", update("ADD", "two")], status="UNKNOWN",
                   detail="G_ATOMICRMW_ADD" + ACCESSES),
    # Correct only if no other thread writes to the memory.
    "one_thread_load": pair(["G_STORE %x(i32), %p(p1) :: (store (s32), addrspace 1)", LOAD],
                            ["G_STORE %x(i32), %p(p1) :: (store (s32), addrspace 1)", LOAD.replace("%r", "%o"), "%r:_(i32) = COPY %x(i32)"],
                            status="UNKNOWN", detail="kernel did not discharge the complete claim"),
    "moved": pair([PLAIN, update("ADD")], [update("ADD"), PLAIN], status="UNKNOWN", detail="G_ATOMICRMW_ADD" + ACCESSES),
    "moved_same_address": pair([PLAIN.replace("%q", "%p"), update("ADD")], [update("ADD"), PLAIN.replace("%q", "%p")], status="UNKNOWN",
                               detail="G_ATOMICRMW_ADD" + ACCESSES),
    "made_plain": pair([LOAD], [LOAD.replace("acquire ", "")], status="UNKNOWN", detail="G_LOAD" + ACCESSES),
    # The value in memory is 0 for one thread. The operations are different for another value.
    "other_operation": pair(["%x0:_(i32) = G_CONSTANT i32 0", STORE.replace("%x", "%x0"), update("ADD")],
                            ["%x0:_(i32) = G_CONSTANT i32 0", STORE.replace("%x", "%x0"), update("OR")], status="UNKNOWN",
                            detail="kernel did not discharge the complete claim"),
    "float_operand": pair([update("FADD", "f", "f32")], ["%g:_(f32) = G_FNEG %f", update("FADD", "g", "f32")], ["r:f32"], "UNKNOWN",
                          "the value that an atomic operation writes is not known: G_ATOMICRMW_FADD"),
    # Two different additions with one memory type.
    "half_to_bfloat": pair(half("f16"), half("bf16"), ["z"], "UNKNOWN", "G_ATOMICRMW_FADD" + ACCESSES),
}
LOOP = ["bb.0:", "successors: %bb.1", "liveins: $vgpr0_vgpr1, $vgpr4", "%p:_(p1) = COPY $vgpr0_vgpr1", "%x:_(i32) = COPY $vgpr4",
        "%i:_(i32) = G_LOAD %p(p1) :: (load (s32), addrspace 1)", "bb.1:", "successors: %bb.1, %bb.2",
        "%c:_(i32) = G_PHI %i(i32), %bb.0, %r(i32), %bb.1", "%n:_(i32) = G_ADD %c, %x",
        "%r:_(i32), %s:_(i1) = G_ATOMIC_CMPXCHG_WITH_SUCCESS %p(p1), %c, %n :: (load store monotonic monotonic (s32), addrspace 1)",
        "G_BRCOND %s(i1), %bb.2", "G_BR %bb.1", "bb.2:", "$vgpr16 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr16"]
LOCAL, FLAT = "%l:_(p3) = G_INTTOPTR %x(i32)", "%g:_(p0) = G_ADDRSPACE_CAST %p(p1)"
REFUSED = {
    "loop": (body([update("ADD")], ["r"]), LOOP, "UNSUPPORTED", "G_ATOMICRMW_ADD: an atomic access in a function with more than one block"),
    "volatile": pair([update("ADD", flags="volatile "), DEAD], [update("ADD", flags="volatile ")], status="UNSUPPORTED",
                     detail="G_ATOMICRMW_ADD: a volatile atomic access"),
    "volatile_plain": pair([PLAIN.replace("(store (", "(volatile store ("), update("ADD"), DEAD],
                           [PLAIN.replace("(store (", "(volatile store ("), update("ADD")], status="UNSUPPORTED", detail="unsupported store"),
    "memory_flag": pair([update("ADD", flags="dereferenceable "), DEAD], [update("ADD", flags="dereferenceable ")], status="UNSUPPORTED",
                        detail="G_ATOMICRMW_ADD: unsupported memory operand"),
    "fence": pair(["G_FENCE 7, 1", update("ADD"), DEAD], ["G_FENCE 7, 1", update("ADD")], status="UNSUPPORTED",
                  detail="G_FENCE together with a memory access or a call"),
    # The high bits of the result have no meaning, so the flag can make the value poison.
    "trunc_flag": pair([*SMALL, WIDE[0], update("ADD", "c", size=8), LOW[0].replace("G_TRUNC", "nuw G_TRUNC"), LOW[1], DEAD],
                       [*SMALL, WIDE[0], update("ADD", "c", size=8), LOW[0].replace("G_TRUNC", "nuw G_TRUNC"), LOW[1]], ["z"],
                       "UNSUPPORTED", "G_ATOMICRMW_ADD: the flag nuw of a G_TRUNC of the undefined high bits of the result"),
    # The claim names each access of the function, also the plain ones.
    "alias": pair([update("FADD", "f", "f32")], [DEAD, update("FADD", "f", "f32").replace(", addrspace", ", !noalias !1, addrspace")],
                  ["r:f32"], "UNSUPPORTED", "G_ATOMICRMW_FADD: unsupported attribute memory operand metadata"),
    "alias_plain": pair([PLAIN, update("ADD")], [PLAIN.replace(", addrspace", ", !noalias !1, addrspace"), update("ADD")],
                        status="UNSUPPORTED", detail="G_STORE: unsupported attribute memory operand metadata"),
    # A flat address can name a byte of local memory.
    "flat_and_local": pair([LOCAL, FLAT, update("ADD", "y", pointer="l", result="s").replace("p1", "p3").replace("addrspace 1", "addrspace 3"),
                            update("ADD", pointer="g").replace("p1", "p0").replace(", addrspace 1", ""), DEAD],
                           [LOCAL, FLAT, update("ADD", "y", pointer="l", result="s").replace("p1", "p3").replace("addrspace 1", "addrspace 3"),
                            update("ADD", pointer="g").replace("p1", "p0").replace(", addrspace 1", "")], status="UNSUPPORTED",
                           detail="address spaces 0 and 3 can name the same memory"),
    # The pointer and the word are two views of one register.
    "overlap": (scalar([update("ADD", "k")]), scalar([update("ADD", "k"), DEAD]), "UNSUPPORTED", "overlapping GPU views"),
    "high_bits": pair([*SMALL, *WIDE, update("ADD", "c", size=8), DEAD], [*SMALL, *WIDE, update("ADD", "c", size=8)], status="UNSUPPORTED",
                      detail="G_ATOMICRMW_ADD: a use of the undefined high bits of the result"),
}

# Only one side has the atomic operation, next to a floating-point operation. The model with memory and floating point has no atomic access.
SUM = "%a:_(f32) = G_FADD %f, %f"
PRODUCT = ["%m:_(f32) = contract G_FMUL %f, %f", "%a:_(f32) = contract G_FADD %m, %f"]
for op in (*INTEGER, *FLOAT, "CMPXCHG"):
    access = cmpxchg() if op == "CMPXCHG" else update(op, "f", "f32") if op in FLOAT else update(op)
    for context, lines in (("sum", [SUM]), ("licence", PRODUCT)):
        # A cmpxchg has a memory access of another form in the model, and another reason.
        reason = "unsupported memory access" if op == "CMPXCHG" else "an atomic access next to a floating-point operation"
        REFUSED[f"added_{op}_{context}"] = pair(lines, [access, *lines], ["a:f32"], "UNSUPPORTED", reason)
        REFUSED[f"removed_{op}_{context}"] = pair([access, *lines], lines, ["a:f32"], "UNSUPPORTED", reason)

SETS = (("equal", EQUAL, 0), ("aarch64", ARM, 4, "--forward"), ("wrong", WRONG, 4, "--forward"), ("open", OPEN, 5, "--forward"),
        ("refused", REFUSED, 3, "--forward"))
if sys.argv[1] == "prove":
    for case in SETS:
        compare(*case)
else:
    for name, *_ in SETS:
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", name]))
        assert result["status"] == "ACCEPTED", name
        assert result["summary"] == json.loads(Path(name, "report.json").read_bytes())["summary"]
