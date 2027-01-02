"""Check that a value that can be different in each lane does not reach a physical SGPR, in functions without register banks."""
import json
from pathlib import Path
import re
import subprocess
import sys

gm, out = ".lake/build/bin/gmir", Path("uniform-register")
P, Y, X = "%p:_(p1) = COPY $vgpr0_vgpr1", "%y:_(i32) = COPY $sgpr6", "%x:_(i32) = COPY $vgpr4"
S, ONE = "%x:_(i32) = COPY $sgpr5", "%one:_(i32) = G_CONSTANT i32 1"
LOAD = "%l:_(i32) = G_LOAD %p(p1) :: (load (i32), addrspace 1)"
WIDE = "%q:_(i64) = G_LOAD %p(p1) :: (load (i64), addrspace 1)"
TO_SGPR, TO_VGPR = "$sgpr4 = COPY %r(i32)", "$vgpr4 = COPY %r(i32)"
VALUE = "the uniform register {} gets a value that can be different in each lane: it depends on "
BRANCH = "the uniform register SGPR4 is written after a branch that can be different in each lane: it depends on VGPR4"


def pair(*start, ends=(TO_SGPR,), right="%r:_(i32) = G_ADD %y, %l", kind="i32"):
    """The sum of %l and %y, and the same sum with exchanged operands."""
    add = "G_FADD" if kind == "f32" else "G_ADD"
    first = f"%r:_({kind}) = {add} %l, %y"
    return [*start, first, *ends], [*start, right.replace("G_ADD", add).replace("i32", kind), *ends]


def wrong(*start, ends=(TO_SGPR,)):
    return pair(*start, ends=ends, right="%r:_(i32) = G_SUB %l, %y")


def atomic(name, arguments, order="monotonic"):
    return f"%l:_(i32) = {name} %p(p1), {arguments} :: (load store {order} (i32), addrspace 1)"


def blocks(source, value="%y", exits=(), ends=(TO_SGPR,)):
    """A branch on %x. The result is a G_PHI, or each block writes the result register."""
    def side(add):
        start = ["bb.0:", "successors: %bb.1, %bb.2", source, Y, "%v:_(i32) = COPY $vgpr5", ONE,
                 "%b:_(i1) = G_ICMP intpred(eq), %x(i32), %one", "G_BRCOND %b(i1), %bb.2", "G_BR %bb.1"]
        if exits:
            return [*start, "bb.1:", add, exits[0], "S_ENDPGM 0, implicit $sgpr4", "bb.2:", exits[1], "S_ENDPGM 0, implicit $sgpr4"]
        return [*start, "bb.1:", "successors: %bb.3", add, "G_BR %bb.3", "bb.2:", "successors: %bb.3", "G_BR %bb.3",
                "bb.3:", "%r:_(i32) = G_PHI %k(i32), %bb.1, %y(i32), %bb.2", *ends]
    return side(f"%k:_(i32) = G_ADD {value}, %one"), side(f"%k:_(i32) = G_ADD %one, {value}")


def frozen(*body, end=TO_SGPR):
    """The old side writes 0. The new side calculates its result from one undefined value."""
    return [Y, "%r:_(i32) = G_CONSTANT i32 0", end], [Y, "%u:_(i32) = G_IMPLICIT_DEF", *body, end]


# The value of the register depends on the last item of the row.
VARYING = {
    "load": (pair(P, Y, LOAD), "SGPR4", "G_LOAD at MI #2"),
    "load_wrong": (wrong(P, Y, LOAD), "SGPR4", "G_LOAD at MI #2"),
    # Another agent can write between the loads of two lanes.
    "load_uniform_address": (pair(P.replace("vgpr", "sgpr"), Y, LOAD), "SGPR4", "G_LOAD at MI #2"),
    "load_constant": (pair("%p:_(p4) = COPY $sgpr0_sgpr1", Y, LOAD.replace("p1", "p4").replace("addrspace 1", "addrspace 4")), "SGPR4", "G_LOAD at MI #2"),
    "load_trunc": (pair(P, Y, WIDE, "%l:_(i32) = G_TRUNC %q(i64)"), "SGPR4", "G_LOAD at MI #2"),
    "load_unmerge": (pair(P, Y, WIDE, "%l:_(i32), %h:_(i32) = G_UNMERGE_VALUES %q(i64)"), "SGPR4", "G_LOAD at MI #2"),
    "load_zext": (pair(P, Y, "%n:_(i16) = G_LOAD %p(p1) :: (load (i16), addrspace 1)", "%l:_(i32) = G_ZEXT %n(i16)"), "SGPR4", "G_LOAD at MI #2"),
    "load_condition": (pair(P, Y, ONE, LOAD.replace("%l", "%u"), "%c:_(i1) = G_TRUNC %u(i32)", "%l:_(i32) = G_SELECT %c(i1), %one, %y"), "SGPR4",
                       "G_LOAD at MI #3"),
    "load_pointer": (pair(P, Y, "%q:_(p1) = G_LOAD %p(p1) :: (load (p1), addrspace 1)", "%i:_(i64) = G_PTRTOINT %q(p1)", "%l:_(i32) = G_TRUNC %i(i64)"),
                     "SGPR4", "G_LOAD at MI #2"),
    "load_pair": (pair(P, Y, LOAD, ends=("%w:_(i64) = G_MERGE_VALUES %r(i32), %y(i32)", "$sgpr8_sgpr9 = COPY %w(i64)")), "SGPR8_SGPR9", "G_LOAD at MI #2"),
    "load_second_result": (pair(P, Y, LOAD, ends=("$vgpr4 = COPY %y(i32)", TO_SGPR)), "SGPR4", "G_LOAD at MI #2"),
    "load_float": (pair(P, Y.replace("i32", "f32"), LOAD.replace("i32", "f32"), ends=("$sgpr4 = COPY %r(f32)",), kind="f32"), "SGPR4", "G_LOAD at MI #2"),
    "atomic": (pair(P, X, Y, atomic("G_ATOMICRMW_ADD", "%x")), "SGPR4", "G_ATOMICRMW_ADD at MI #3"),
    "atomic_compare": (pair(P, X, Y, atomic("G_ATOMIC_CMPXCHG", "%x, %y", "monotonic monotonic")), "SGPR4", "G_ATOMIC_CMPXCHG at MI #3"),
    "vector_register": (pair(X.replace("%x", "%l"), Y), "SGPR4", "VGPR4"),
    "vector_register_wrong": (wrong(X.replace("%x", "%l"), Y), "SGPR4", "VGPR4"),
    "workitem": (pair(Y, "%z:_(i32) = COPY $vgpr31", "%l:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.x)"), "SGPR4", "G_INTRINSIC at MI #2"),
    # LLVM gives these operations a side effect, and they have no operand from a lane.
    "rounding": (pair(Y, "%l:_(i32) = G_GET_ROUNDING"), "SGPR4", "G_GET_ROUNDING at MI #1"),
    "stack_allocation": (pair(Y, S, "%v:_(p5) = G_DYN_STACKALLOC %x(i32), 1", "%l:_(i32) = G_PTRTOINT %v(p5)"), "SGPR4", "G_DYN_STACKALLOC at MI #2"),
    # Each lane can have another undefined value.
    "undefined": (pair(Y, "%l:_(i32) = G_IMPLICIT_DEF"), "SGPR4", "G_IMPLICIT_DEF at MI #1"),
    "undefined_freeze": (frozen("%f:_(i32) = G_FREEZE %u", "%r:_(i32) = G_XOR %f, %f"), "SGPR4", "G_IMPLICIT_DEF at MI #1"),
    "undefined_freeze_wrong": (frozen("%f:_(i32) = G_FREEZE %u", "%r:_(i32) = G_OR %f, %y"), "SGPR4", "G_IMPLICIT_DEF at MI #1"),
    "phi_branch": (blocks(X), "SGPR4", "VGPR4"),
    "phi_value": (blocks(S, "%v"), "SGPR4", "VGPR5"),
}
# Each block writes the result register.
EXITS = ("$sgpr4 = COPY %k(i32)", "$sgpr4 = COPY %y(i32)")
# S_SETPC_B64 leaves the function. Its first operand is the target, and its other operands are outputs, not conditions.
LEAVE = "S_SETPC_B64 undef $sgpr30_sgpr31, implicit $vgpr4, implicit $sgpr4"
TARGET = ("$sgpr30_sgpr31 = COPY %t(i64)", "S_SETPC_B64 $sgpr30_sgpr31, implicit $vgpr4")
VARYING |= {
    "leave_value": (blocks(S, ends=(TO_VGPR, "$sgpr4 = COPY %v(i32)", LEAVE)), "SGPR4", "VGPR5"),
    "leave_target": (blocks(S, ends=(TO_VGPR, "%t:_(i64) = G_MERGE_VALUES %v(i32), %y(i32)", *TARGET)), "SGPR30_SGPR31", "VGPR5"),
}
# The value of the register is equal in all lanes, but not each lane goes to the block that writes it.
BRANCHES = {
    "branch_exits": blocks(X, exits=EXITS),
    "leave_branch": blocks(X, ends=(TO_VGPR, "$sgpr4 = COPY %y(i32)", LEAVE)),
}
# The value has one value for the wave, or the result is in a VGPR.
RIGHT = {
    "uniform": pair(S.replace("%x", "%l"), Y),
    "uniform_phi": blocks(S),
    "uniform_exits": blocks(S, exits=EXITS),
    "vector_result": pair(P, Y, LOAD, ends=(TO_VGPR,)),
    "vector_phi": blocks(X, ends=(TO_VGPR,)),
    # A function with banks refuses this operation with an SGPR result.
    "uniform_rotate": pair(Y, S, "%l:_(i32) = G_ROTL %x, %y(i32)"),
    "undefined_vector_result": pair(Y, "%l:_(i32) = G_IMPLICIT_DEF", ends=(TO_VGPR,)),
    "undefined_freeze_vector_result": frozen("%f:_(i32) = G_FREEZE %u", "%r:_(i32) = G_XOR %f, %f", end=TO_VGPR),
    "leave_uniform": blocks(S, ends=(TO_VGPR, "$sgpr4 = COPY %y(i32)", LEAVE)),
    "leave_uniform_target": blocks(S, ends=(TO_VGPR, "%t:_(i64) = G_MERGE_VALUES %x(i32), %y(i32)", *TARGET)),
    "two_results": pair(P, Y, LOAD, ends=(TO_VGPR, "$sgpr4 = COPY %y(i32)")),
}
CASES = {name: case for name, (case, _, _) in VARYING.items()} | BRANCHES | RIGHT


def function(name, lines):
    live = sorted(set(re.findall(r"COPY (\$\w+)", " ".join(lines))))
    if not lines[0].startswith("bb."):
        lines = ["bb.0:", *lines]
    if not any(line.startswith(("S_ENDPGM", "S_SETPC_B64")) for line in lines):
        lines = [*lines, "S_ENDPGM 0" + "".join(f", implicit {line.split()[0]}" for line in lines if line.startswith("$"))]
    at = 2 if lines[1].startswith("successors") else 1
    lines = [*lines[:at], "liveins: " + ", ".join(live), *lines[at:]]
    return f"---\nname: {name}\ntracksRegLiveness: true\nbody: |\n" + "".join(
        ("  " if line.startswith("bb.") else "    ") + line + "\n" for line in lines) + "...\n"


def files(stem):
    head = ('--- |\n  target triple = "amdgcn-amd-amdhsa"\n' + "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in CASES) +
            '  attributes #0 = { "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }\n...\n')
    paths = [Path(f"{stem}-{side}.mir") for side in (0, 1)]
    for side, path in enumerate(paths):
        path.write_text(head + "".join(function(name, case[side]) for name, case in CASES.items()))
    return paths


def check(rows):
    assert rows.keys() == CASES.keys(), rows.keys()
    for name, row in rows.items():
        if name in RIGHT:
            assert (row["status"], row["scope"]) == ("PROVED", "Function"), (name, row)
            continue
        reason = BRANCH
        if name in VARYING:
            _, register, source = VARYING[name]
            reason = VALUE.format(register) + source
        assert (row["status"], row["reason"]) == ("UNSUPPORTED", reason), (name, row)


if __name__ == "__main__":
    if sys.argv[1] == "prove":
        result = subprocess.run([gm, "diff", *files(out), "--forward", "--strict-ci", "--output", out], capture_output=True, text=True)
        assert result.returncode == 6, (result.returncode, result.stdout, result.stderr)
        check(json.loads(result.stdout)["runs"][0]["functions"])
    else:
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", out]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1, result
