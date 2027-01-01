"""Check the flags that can make a result poison, and that no model of the tool reads for their opcode.

LLVM can read such a flag on each opcode. So a new flag has no verdict. A flag of the old side gives the old side more behaviors:
a proof without the flag is right, but a counterexample is not, because the old result can be poison for the same inputs."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
evidence = Path("unread-flags-evidence")
P, R, N, S = "PROVED", "REFUTED", "UNKNOWN", "UNSUPPORTED"
HEAD = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
TAIL = '  attributes #0 = { "target-cpu"="gfx1250" }\n...\n'
ENTRY = ["%x:_(i32) = COPY $vgpr0", "%y:_(i32) = COPY $vgpr1", "%z:_(i32) = COPY $vgpr2", "%c:_(i1) = G_TRUNC %z(i32)"]
FLOAT = ["%x:_(f32) = COPY $vgpr0", "%y:_(f32) = COPY $vgpr1", "%p:_(p5) = COPY $vgpr2"]
OR, SELECT = "nnan on G_OR", "exact on G_SELECT"


def either(flag="", args="%x, %y"):
    return [*ENTRY, f"%r:_(i32) = {flag}G_OR {args}"]


def select(flag="", args="%x, %y"):
    return [*ENTRY, f"%r:_(i32) = {flag}G_SELECT %c, {args}"]


def lanes(flag="", args="%v, %w"):
    return [*ENTRY[:2], "%v:_(<2 x i16>) = G_BITCAST %x(i32)", "%w:_(<2 x i16>) = G_BITCAST %y(i32)",
            f"%o:_(<2 x i16>) = {flag}G_OR {args}", "%r:_(i32) = G_BITCAST %o(<2 x i16>)"]


def memory(flag="", args="%a, %y"):
    return [*ENTRY[:2], "%p:_(p1) = COPY $vgpr2_vgpr3", "%a:_(i32) = G_LOAD %p(p1) :: (load (i32), addrspace 1)",
            f"%r:_(i32) = {flag}G_OR {args}"]


def blocks(flag="", args="%x, %y"):
    """The operation is in the first successor. The second one returns %y."""
    return [*ENTRY, "G_BRCOND %c(i1), %bb.1", "G_BR %bb.2", None, f"%r:_(i32) = {flag}G_OR {args}", "$vgpr0 = COPY %r(i32)",
            "SI_RETURN implicit $vgpr0", None, "$vgpr0 = COPY %y(i32)", "SI_RETURN implicit $vgpr0"]


def flow(flag="", args="%x, %y"):
    return [*FLOAT, f"%a:_(f32) = G_FADD {args}", "%i:_(i32) = G_BITCAST %a(f32)",
            "%j:_(i32) = G_LOAD %p(p5) :: (load (i32), addrspace 5)", f"%o:_(i32) = {flag}G_OR %i, %j", "%r:_(f32) = G_BITCAST %o(i32)"]


ZERO = "%k:_(i32) = G_CONSTANT i32 0"
SUM = {False: ["%a:_(i32) = G_ADD %x, %y"], True: [ZERO, "%n:_(i32) = G_SUB %k, %y", "%a:_(i32) = G_SUB %x, %n"]}


def apart(operation, long, before=()):
    """Two separate changes with equal instructions between them, so that the pair has more than one region."""
    return [*ENTRY[:3], *SUM[long], *before, operation.replace("%r:", "%d:" if long else "%r:"),
            *(["%r:_(i32) = G_ADD %d, %k"] if long else [])]


MIX, TEST = ["%q:_(i32) = G_XOR %a, %z"], ["%c:_(i1) = G_ICMP intpred(ult), %a(i32), %z"]
BYTES = ["%p:_(p1) = COPY $vgpr2_vgpr3", "%z:_(i32) = G_LOAD %p(p1) :: (load (i32), addrspace 1)", *MIX]


def apart_memory(flag, long):
    """The same with a load between the two changes."""
    return [line for line in apart(f"%r:_(i32) = {flag}G_OR %q, %x", long, BYTES) if line != ENTRY[2]]


# Each shape: the function, its flag, the text of the flag, the operands of an equal function, and the operands of a wrong one.
SHAPES = {
    "or": (either, "nnan ", OR, "%y, %x", "%x, %x"),
    "lanes": (lanes, "nnan ", OR, "%w, %v", "%v, %v"),
    "memory": (memory, "nnan ", OR, "%y, %a", "%a, %a"),
    "flow": (flow, "nnan ", OR, "%y, %x", "%x, %x"),
    "blocks": (blocks, "nnan ", OR, "%y, %x", "%x, %x"),
    "select": (select, "exact ", SELECT, None, "%y, %x"),
}
# The old side, the new side, the status of the two directions, and the flag that the reason of each direction names.
CASES = {
    # The model reads the other flag of this instruction.
    "disjoint_read": (either("disjoint "), either(args="%y, %x"), P, R, None, None),
    "disjoint_and_unread": (either("nnan disjoint "), either(args="%y, %x"), P, N, None, OR),
}
for shape, (body, flag, name, equal, wrong) in SHAPES.items():
    same = (equal,) if equal else ()
    CASES |= {
        f"{shape}_new": (body(), body(flag, *same), S, None, name, None),
        f"{shape}_both": (body(flag), [*body(flag, *same), *(() if equal else ["%u:_(i32) = COPY %x(i32)"])],
                          S, None, name, None),
        f"{shape}_old": (body(flag), body("", *same), P, N, None, name),
        f"{shape}_new_wrong": (body(), body(flag, wrong), S, None, name, None),
        f"{shape}_old_wrong": (body(flag), body("", wrong), N, N, name, name),
        f"{shape}_wrong": (body(), body("", wrong), R, R, None, None),
    }
# The two sides have a different number of instructions, in each direction. The last row is wrong without the flag.
for name, old, new in (("longer", False, True), ("shorter", True, False)):
    CASES |= {
        f"{name}_or": (apart("%r:_(i32) = nnan G_OR %q, %x", old, MIX), apart("%r:_(i32) = G_OR %q, %x", new, MIX), P, N, None, OR),
        f"{name}_select": (apart("%r:_(i32) = exact G_SELECT %c, %x, %z", old, TEST),
                           apart("%r:_(i32) = G_SELECT %c, %x, %z", new, TEST), P, N, None, SELECT),
        f"{name}_memory": (apart_memory("nnan ", old), apart_memory("", new), P, N, None, OR),
        f"{name}_wrong": (apart("%r:_(i32) = nnan G_OR %q, %x", old, MIX), apart("%r:_(i32) = G_OR %q, %y", new, MIX), N, N, OR, OR),
    }


def function(name, lines):
    text = f"---\nname: {name}\ntracksRegLiveness: true\nbody: |\n  bb.0:\n"
    if None in lines:
        text += "    successors: %bb.1, %bb.2\n"
    else:
        lines = [*lines, f"$vgpr0 = COPY %r({'f32' if '%r:_(f32)' in ' '.join(lines) else 'i32'})", "SI_RETURN implicit $vgpr0"]
    text += "    liveins: $vgpr0, $vgpr1, $vgpr2, $vgpr3\n"
    block = 0
    for line in lines:
        block += line is None
        text += f"\n  bb.{block}:\n" if line is None else f"    {line}\n"
    return text + "...\n"


def module(side):
    return (HEAD + "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in CASES) + TAIL
            + "".join(function(name, case[side]) for name, case in CASES.items()))


def run(*args, code):
    result = subprocess.run([gm, *args], capture_output=True, text=True)
    assert result.returncode == code, (args, result.returncode, result.stdout[:3000], result.stderr[:3000])
    return json.loads(result.stdout) if result.stdout else result.stderr


def check(rows):
    assert set(rows) == set(CASES), rows
    for name, (_, _, forward, reverse, first, second) in CASES.items():
        row = rows[name]
        back = row.get("reverse", {})
        assert row.get("forwardStatus", row["status"]) == forward, (name, row)
        assert back.get("status") == reverse, (name, row)
        if first:
            assert first in row["reason"] and "flag" in row["reason"], (name, row)
        if second:
            assert back["reason"].startswith(f"unsupported flag {second}: "), (name, row)
        # A direction with a verdict from a function without the flag on its old side has no such field.
        assert row.get("ignoredFlag") == (second if forward != S else None), (name, row)


if __name__ == "__main__" and sys.argv[1] == "prove":
    for path, side in (("unread-old.mir", 0), ("unread-new.mir", 1)):
        Path(path).write_text(module(side))
    check(run("diff", "unread-old.mir", "unread-new.mir", "--strict-ci", "--output", evidence, code=4)["runs"][0]["functions"])

if __name__ == "__main__" and sys.argv[1] == "replay":
    assert run("replay", "--strict", "--evidence", evidence, code=0)["status"] == "ACCEPTED"
    # Evidence without the field would hide that the tool ignored a flag.
    report = evidence / "report.json"
    saved = report.read_text()
    changed = saved.replace('"ignoredFlag":"nnan on G_OR",', "", 1)
    assert changed != saved
    report.write_text(changed)
    assert "mismatch" in run("replay", "--strict", "--evidence", evidence, code=2)
    report.write_text(saved)
