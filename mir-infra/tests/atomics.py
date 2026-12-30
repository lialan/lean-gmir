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
  !tags = !{!0}
  !0 = !{!"amdgpu-synchronize-as", !"local"}
...
'''
ENTRY = ["%p:_(p1) = COPY $vgpr0_vgpr1", "%q:_(p1) = COPY $vgpr2_vgpr3", "%x:_(i32) = COPY $vgpr4", "%y:_(i32) = COPY $vgpr5"]


def body(lines, outputs):
    """The function reads only the inputs that it uses. An output has the type i32, or the type after its name."""
    copies = [f"$vgpr{16 + i} = COPY %{o.partition(':')[0]}({o.partition(':')[2] or 'i32'})" for i, o in enumerate(outputs)]
    end = ", ".join(["S_ENDPGM 0", *(f"implicit $vgpr{16 + i}" for i in range(len(outputs)))])
    used = set(re.findall(r"%(\w+)", " ".join([*lines, *copies])))
    entry = [line for line in ENTRY if line[1:line.index(":")] in used]
    return ["bb.0:", "liveins: " + ", ".join(f"$vgpr{i}" for i in range(7)), *entry, *lines, *copies, end]


def module(cases, side):
    """The cases of one file have one target. An AArch64 body has its own return."""
    arm = any("RET_ReallyLR" in line for case in cases.values() for line in case[side])
    head, tail = ('--- |\n  target triple = "aarch64-linux-gnu"\n', "...\n") if arm else (HEAD, TAIL)
    names = "".join(f"  define void @{name}() {'' if arm else '#0 '}{{\n    unreachable\n  }}\n" for name in cases)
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
        else:
            assert detail in row["reason"] and "witness" not in row and "claim" not in row, (name, row)


def pair(old, new, outputs=("r",), status="PROVED", detail=""):
    """`detail` is a part of the reason."""
    return body(old, outputs), body(new, outputs), status, detail


def cmpxchg(success=False, compare="x", new="y", order="acq_rel monotonic", ty="i32", size=32):
    results = f"%r:_({ty}), %s:_(i1)" if success else f"%r:_({ty})"
    return (f"{results} = G_ATOMIC_CMPXCHG{'_WITH_SUCCESS' if success else ''} %p(p1), %{compare}, %{new} :: "
            f"(load store {order} (s{size}), addrspace 1)")


LOAD, STORE = "%r:_(i32) = G_LOAD %p(p1) :: (load acquire (s32), addrspace 1)", "G_STORE %x(i32), %p(p1) :: (store release (s32), addrspace 1)"
DEAD = "%dead:_(i32) = G_ADD %x, %x"
FLAG = "%z:_(i32) = G_ZEXT %s(i1)"
SMALL = ["%a:_(i8) = G_TRUNC %x(i32)", "%b:_(i8) = G_TRUNC %y(i32)"]
OLD = "%z:_(i32) = G_ZEXT %r(i8)"
WIDE = ["%c:_(i32) = G_ANYEXT %a(i8)", "%d:_(i32) = G_ANYEXT %b(i8)"]
LOW = ["%t:_(i8) = G_TRUNC %r(i32)", "%z:_(i32) = G_ZEXT %t(i8)"]
MASK = "%m:_(i32) = G_CONSTANT i32 255"
EQUAL = {
    "cmpxchg": pair([cmpxchg(), DEAD], [cmpxchg()]),
    "cmpxchg_flag": pair([cmpxchg(True), FLAG, DEAD], [cmpxchg(True), FLAG], ["r", "z"]),
    "cmpxchg_lowered": pair([cmpxchg(True), FLAG], [cmpxchg(), "%s:_(i1) = G_ICMP intpred(eq), %r(i32), %x", FLAG], ["r", "z"]),
    "cmpxchg_widened": pair([*SMALL, cmpxchg(compare="a", new="b", ty="i8", size=8), OLD],
                            [*SMALL, *WIDE, cmpxchg(compare="c", new="d", size=8), *LOW], ["z"]),
    "load": pair([LOAD, DEAD], [LOAD]),
    "store": pair([STORE, DEAD], [STORE], []),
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
}
WRONG = {
    "cmpxchg_swapped": pair([cmpxchg()], [cmpxchg(compare="y", new="x")], status="REFUTED"),
    "cmpxchg_inverted": pair([cmpxchg(True), FLAG], [cmpxchg(), "%s:_(i1) = G_ICMP intpred(ne), %r(i32), %x", FLAG], ["r", "z"], "REFUTED"),
    "store_value": pair([STORE], [STORE.replace("%x", "%y")], [], "REFUTED"),
    "load_address": pair([LOAD], [LOAD.replace("%p", "%q")], status="REFUTED"),
}
ACCESSES = ": the order, the number or the attributes of the memory accesses is different"
OPEN = {
    "failure_ordering": pair([cmpxchg()], [cmpxchg(order="acq_rel acquire")], status="UNKNOWN", detail="G_ATOMIC_CMPXCHG" + ACCESSES),
    # Correct only if no other thread writes to the memory.
    "one_thread_load": pair(["G_STORE %x(i32), %p(p1) :: (store (s32), addrspace 1)", LOAD],
                            ["G_STORE %x(i32), %p(p1) :: (store (s32), addrspace 1)", LOAD.replace("%r", "%o"), "%r:_(i32) = COPY %x(i32)"],
                            status="UNKNOWN", detail="kernel did not discharge the complete claim"),
    "made_plain": pair([LOAD], [LOAD.replace("acquire ", "")], status="UNKNOWN", detail="G_LOAD" + ACCESSES),
}
SETS = (("equal", EQUAL, 0), ("aarch64", ARM, 0, "--forward"), ("wrong", WRONG, 4, "--forward"), ("open", OPEN, 5, "--forward"))
if sys.argv[1] == "prove":
    for case in SETS:
        compare(*case)
else:
    for name, *_ in SETS:
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", name]))
        assert result["status"] == "ACCEPTED", name
        assert result["summary"] == json.loads(Path(name, "report.json").read_bytes())["summary"]
