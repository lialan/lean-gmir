"""Check a store that only one of the two sides has.

A store to memory of the caller is an effect of the function. So a change that removes, adds or moves it is wrong, if the final
bytes differ for a memory in which both sides have defined behavior. A store to a stack object of the function is no effect, and
a store of a value that the memory already has is no difference. These pairs must never be REFUTED."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
evidence = Path("one-sided-store-evidence")
P, R, N, S = "PROVED", "REFUTED", "UNKNOWN", "UNSUPPORTED"
HEAD = """--- |
  target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-n32:64-S32-A5-G1"
  target triple = "amdgcn-amd-amdhsa"
"""
TAIL = """  attributes #0 = { "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }
...
"""
VECTOR = ["%p:_(p1) = COPY $vgpr0_vgpr1", "%q:_(p1) = COPY $vgpr2_vgpr3", "%x:_(i32) = COPY $vgpr4", "%y:_(i32) = COPY $vgpr5"]
SCALAR = ["%p:_(p1) = COPY $sgpr0_sgpr1", *VECTOR[1:]]
STACK = "%f:_(p5) = G_FRAME_INDEX %stack.0.s0"


def store(value, pointer, *, align=4, bits=32, space=1):
    return f"G_STORE {value}(i{bits}), {pointer}(p{space}) :: (store (s{bits}), align {align}, addrspace {space})"


def body(*middle, exits=("$vgpr16 = COPY %x(i32)",), entry=VECTOR):
    return [*entry, *middle, *exits]


def space(number, *middle):
    register = "$vgpr0_vgpr1" if number in (1, 4) else "$vgpr0"
    return body(*middle, entry=[f"%p:_(p{number}) = COPY {register}", "%x:_(i32) = COPY $vgpr4"])


X, Y, OTHER = store("%x", "%p"), store("%y", "%p"), store("%y", "%q")
BOTH = ("$vgpr16 = COPY %x(i32)", "$vgpr17 = COPY %y(i32)")
LOAD = "%l:_(i32) = G_LOAD %p(p1) :: (load (s32), align 4, addrspace 1)"
LOADED = ("$vgpr16 = COPY %l(i32)",)
# The old side, the new side, and the status of the two directions. `None` is a pair without a reverse answer.
CASES = {
    "removed": (body(X, exits=BOTH), body(exits=BOTH), R, R),
    "other_address": (body(X), body(store("%x", "%q")), R, R),
    "other_value": (body(X), body(Y), R, R),
    "narrower": (body(X), body("%h:_(i16) = G_TRUNC %x(i32)", store("%h", "%p", align=2, bits=16)), R, R),
    "last_removed": (body(X, Y), body(X), R, R),
    "other_order": (body(X, OTHER), body(OTHER, X), R, R),
    "other_pointer_removed": (body(X, OTHER, exits=BOTH), body(X, exits=BOTH), R, R),
    "other_exit": (body(X, exits=BOTH), body(X, exits=("$vgpr16 = COPY %y(i32)", "$vgpr17 = COPY %y(i32)")), R, R),
    # These changes are right, and the final bytes are equal. This form has no proof.
    "overwritten": (body(X, Y), body(Y), N, N),
    "repeated": (body(X), body(X, X), N, N),
    "moved": (body("%s:_(i32) = G_ADD %x, %y", X, exits=("$vgpr16 = COPY %s(i32)",)),
              body(X, "%s:_(i32) = G_ADD %y, %x", exits=("$vgpr16 = COPY %s(i32)",)), N, N),
    # The other direction needs a stronger alignment, but the search looks only for a different result.
    "weaker_alignment": (body(X), body(store("%x", "%p", align=1)), N, N),
    "loaded_value": (body(LOAD, exits=LOADED), body(LOAD, store("%l", "%p"), exits=LOADED), S, None),
    # A scalar register, a volatile store and a function without a result have no model here.
    "scalar_exit": (body(X, exits=("$sgpr4 = COPY %x(i32)",)), body(exits=("$sgpr4 = COPY %x(i32)",)), S, None),
    "scalar_pointer": (body(X, entry=SCALAR), body(entry=SCALAR), S, None),
    "volatile": (body(X.replace("(store", "(volatile store")), body(), S, None),
    "no_result": (body(X, exits=()), body(exits=()), S, None),
    # Nobody can read a stack object after the function.
    "stack_removed": (body(STACK, store("%x", "%f", space=5)), body(STACK), S, None),
    "stack_added": (body(STACK), body(STACK, store("%x", "%f", space=5)), S, None),
    "global_removed": (space(1, X), space(1), R, R),
    "local_removed": (space(3, store("%x", "%p", space=3)), space(3), S, None),
    "constant_removed": (space(4, store("%x", "%p", space=4)), space(4), S, None),
    "private_removed": (space(5, store("%x", "%p", space=5)), space(5), S, None),
}


def module(side):
    text = HEAD
    for name in CASES:
        local = "    %s0 = alloca i32, align 4, addrspace(5)\n" if name.startswith("stack_") else ""
        text += f"  define void @{name}() #0 {{\n{local}    unreachable\n  }}\n"
    text += TAIL
    for name, case in CASES.items():
        live = sorted({line.split("COPY ")[1] for pair in case[:2] for line in pair if " = COPY $" in line})
        frame = "stack:\n  - { id: 0, name: s0, size: 4, alignment: 4 }\n" if name.startswith("stack_") else ""
        exits = [f"implicit {line.split(' =')[0]}" for line in case[side] if line.startswith("$")]
        lines = [f"liveins: {', '.join(live)}", *case[side], ", ".join(["S_ENDPGM 0", *exits])]
        text += f"---\nname: {name}\ntracksRegLiveness: true\n{frame}body: |\n  bb.0:\n" + "".join(f"    {x}\n" for x in lines) + "...\n"
    return text


def run(*args, code):
    result = subprocess.run([gm, *args], capture_output=True, text=True)
    assert result.returncode == code, (args, result.returncode, result.stdout[:3000], result.stderr[:3000])
    return json.loads(result.stdout) if result.stdout else result.stderr


if __name__ == "__main__" and sys.argv[1] == "prove":
    for name, side in (("store-old.mir", 0), ("store-new.mir", 1)):
        Path(name).write_text(module(side))
    report = run("diff", "store-old.mir", "store-new.mir", "--strict-ci", "--output", evidence, code=4)
    rows = report["runs"][0]["functions"]
    assert set(rows) == set(CASES), rows
    for name, (_, _, forward, reverse) in CASES.items():
        row = rows[name]
        assert row.get("forwardStatus", row["status"]) == forward, (name, row)
        assert row.get("reverse", {}).get("status") == reverse, (name, row)
        if forward == R:
            assert row["witness"] and row["reverse"]["witness"], (name, row)
        if name.startswith("stack_"):
            assert row["reason"] == "missing or nonempty frame", (name, row)

if __name__ == "__main__" and sys.argv[1] == "replay":
    report = run("replay", "--strict", "--evidence", evidence, code=0)
    assert (report["status"], report["summary"]["verdict"]) == ("ACCEPTED", "REFUTED"), report
    # The kernel calculates the final bytes, so the evidence cannot state another byte.
    path = evidence / "report.json"
    report = json.loads(path.read_text())
    row = next(iter(report["runs"]))["functions"]["removed"]
    row["witness"][1][0][1][0] ^= 1
    path.write_text(json.dumps(report, sort_keys=True, separators=(",", ":")) + "\n")
    run("replay", "--strict", "--evidence", evidence, code=2)
