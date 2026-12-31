"""A value that depends on a register without a value and that has more than one use gets no verdict.

LangRef, "Undefined Values": 'an `undef` "variable" can arbitrarily change its value over its "live range"', and an operation on
such a value can also have an undefined result. The models give one value to all uses of a register, so an answer can be wrong
for such a function. The result of G_FREEZE is one value, and a value with one use has the same meaning in both readings."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
generic, selected, rewrites = Path("undefined-generic"), Path("undefined-selected"), Path("undefined-rewrites")
interface = Path("undefined-interface")
P, R, N, S = "PROVED", "REFUTED", "UNKNOWN", "UNSUPPORTED"
USES = "depends on a register without a value, and it has more than one use"
AGAIN = "depends on a register without a value, and its use can execute more than one time"
READ = "a stored value depends on a register without a value, and a later G_LOAD can read it"
COUNT = "choice use count"
COPIES = "depends on a register without a value, and the instruction copies a part of it to more than one place"
LIMITED = "depends on a register without a value, and LLVM can give the result a value that the operation cannot give"
HEAD = """--- |
  target triple = "amdgcn-amd-amdhsa"
"""
TAIL = """  attributes #0 = { "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }
...
"""
X, PTR = "%x:_(i32) = COPY $vgpr0", "%p:_(p1) = COPY $vgpr6_vgpr7"
ZERO, ONE = "%z:_(i32) = G_CONSTANT i32 0", "%k1:_(i32) = G_CONSTANT i32 1"
UNDEF = "%u:_(i32) = G_IMPLICIT_DEF"
FREEZE = "%f:_(i32) = G_FREEZE %u"
XOR = "%r:_(i32) = G_XOR %u, %u"


def ret(*values):
    names = [f"$vgpr{k}" for k in range(len(values))]
    copies = [f"{name} = COPY {value}(i32)" for name, value in zip(names, values)]
    return [*copies, "S_ENDPGM 0, implicit " + ", implicit ".join(names)]


def one(*body):
    return ["bb.0:", *body]


def store(value):
    return f"G_STORE {value}(i32), %p(p1) :: (store (s32), addrspace 1)"


def load(name):
    return f"{name}:_(i32) = G_LOAD %p(p1) :: (load (s32), addrspace 1)"


def flow(body):
    """The same body with one floating-point result. Only the model for such functions has choices with blocks or memory."""
    lines = []
    for line in body:
        if line == "bb.0:" or line.startswith("successors") and len(lines) == 1:
            lines.append(line)
        elif "%fx" not in "".join(lines):
            lines += ["%fx:_(f32) = COPY $vgpr1", "%fs:_(f32) = G_FADD %fx, %fx", line]
        elif line.startswith("S_ENDPGM"):
            lines += ["$vgpr3 = COPY %fs(f32)", line + ", implicit $vgpr3"]
        else:
            lines.append(line)
    return lines


def diamond(entry, join, value):
    return flow(["bb.0:", "successors: %bb.1, %bb.2", X, ZERO, *entry, "%c:_(i1) = G_ICMP intpred(eq), %x(i32), %z",
                 "G_BRCOND %c(i1), %bb.1", "G_BR %bb.2", "bb.1:", "successors: %bb.3", "G_BR %bb.3", "bb.2:",
                 "successors: %bb.3", "G_BR %bb.3", "bb.3:", *join, *ret(value)])


def loop(entry, phis, body, value):
    """The loop ends after its first iteration if %x is 0 or 1."""
    return flow(["bb.0:", "successors: %bb.1", X, ZERO, ONE, *entry, "G_BR %bb.1", "bb.1:", "successors: %bb.1, %bb.2",
                 "%n:_(i32) = G_PHI %z(i32), %bb.0, %n1(i32), %bb.1", *phis, *body, "%n1:_(i32) = G_ADD %n, %k1",
                 "%c:_(i1) = G_ICMP intpred(ult), %n1(i32), %x", "G_BRCOND %c(i1), %bb.1", "G_BR %bb.2", "bb.2:", *ret(value)])


NOTHING = one(ZERO, *ret("%z"))
PART = "%q:_(i32) = G_PHI %u(i32), %bb.1, %x(i32), %bb.2"
V = "<2 x i32>"
PAIR = ["%x:_(i32) = COPY $vgpr0", "%y:_(i32) = COPY $vgpr1", f"%n:_({V}) = G_BUILD_VECTOR %x(i32), %y(i32)",
        "%k1:_(i32) = G_CONSTANT i32 1", f"%k:_({V}) = G_BUILD_VECTOR %k1(i32), %k1(i32)"]
WIDE = f"%u:_({V}) = G_IMPLICIT_DEF"
RESULT = [f"$vgpr0_vgpr1 = COPY %r({V})", "S_ENDPGM 0, implicit $vgpr0_vgpr1"]
# Copy each lane of %a, and add the two copies.
PARTS = [f"%s:_(<4 x i32>) = G_SHUFFLE_VECTOR %a({V}), %n, shufflemask(0, 0, 1, 1)",
         "%b0:_(i32), %b1:_(i32), %b2:_(i32), %b3:_(i32) = G_UNMERGE_VALUES %s(<4 x i32>)", "%r0:_(i32) = G_ADD %b0, %b1",
         "%r1:_(i32) = G_ADD %b2, %b3", f"%r:_({V}) = G_BUILD_VECTOR %r0(i32), %r1(i32)", *RESULT]


def doubled(*body):
    """2 * %a as a shift and as a sum of two uses of %a."""
    return [one(*PAIR, *body, f"%r:_({V}) = {last}", *RESULT) for last in ("G_SHL %a, %k", "G_ADD %a, %a")]


# The old side, the new side and the answer. For UNSUPPORTED, the end of the reason.
CASES = {
    # The sum is odd for two different values of %a.
    "vector_sum": (*doubled(WIDE, f"%a:_({V}) = G_ADD %n, %u"), USES),
    "vector_copy": (*doubled(WIDE, f"%b:_({V}) = G_ADD %n, %u", f"%a:_({V}) = COPY %b({V})"), USES),
    "vector_lane": (*doubled(UNDEF, f"%a:_({V}) = G_BUILD_VECTOR %u(i32), %x(i32)"), USES),
    # Each register has one use, but the shuffle puts one undefined lane into two lanes. The combiner makes such a shuffle a
    # G_IMPLICIT_DEF (propagate_undef_all_ops_shuffle_vector), so the two lanes can be different.
    "copied": (doubled(WIDE, f"%a:_({V}) = G_ADD %n, %u")[0], one(*PAIR, WIDE, f"%a:_({V}) = G_ADD %n, %u", *PARTS), COPIES),
    # The shuffle copies the lane that has a value.
    "copied_defined": (one(*PAIR, f"%r:_({V}) = G_BUILD_VECTOR %x(i32), %x(i32)", *RESULT),
                       one(*PAIR, UNDEF, f"%w:_({V}) = G_BUILD_VECTOR %x(i32), %u(i32)",
                           f"%r:_({V}) = G_SHUFFLE_VECTOR %w({V}), %n, shufflemask(0, 0)", *RESULT), P),
    # unary_undef_to_undef: an integer that no f32 has is a possible result in LLVM and not in the model.
    "limited": (one(X, "%u:_(f32) = G_IMPLICIT_DEF", "%r:_(i32) = G_FPTOSI %u(f32)", *ret("%r")),
                one(X, "%r:_(i32) = G_IMPLICIT_DEF", *ret("%r")), LIMITED),
    # The same pairs without an undefined value.
    "vector_defined": (*doubled(f"%a:_({V}) = G_ADD %n, %k"), P),
    "vector_wrong": (doubled(f"%a:_({V}) = G_ADD %n, %k")[0], doubled(f"%a:_({V}) = G_SUB %n, %k")[1], R),
    "xor": (NOTHING, one(UNDEF, XOR, *ret("%r")), COUNT),
    "frozen": (NOTHING, one(UNDEF, FREEZE, "%r:_(i32) = G_XOR %f, %f", *ret("%r")), P),
    "result_twice": (flow(one(X, "%r:_(i32) = G_CONSTANT i32 0", *ret("%r"))),
                     flow(one(X, UNDEF, "%a:_(i32) = G_ADD %u, %x", "%r:_(i32) = G_XOR %a, %a", *ret("%r"))), USES),
    "store_result": (flow(one(PTR, X, UNDEF, store("%u"), *ret("%u"))),
                     flow(one(PTR, X, UNDEF, store("%u"), "%v:_(i32) = G_IMPLICIT_DEF", *ret("%v"))), USES),
    # LangRef: a load after `store undef` gives undef. So the new side is correct.
    "store_forward": (flow(one(PTR, X, UNDEF, store("%u"), load("%a"), *ret("%a"))),
                      flow(one(PTR, X, UNDEF, "%w:_(i32) = G_IMPLICIT_DEF", store("%u"), *ret("%w"))), READ),
    "phi": (diamond([], ["%q:_(i32) = G_PHI %z(i32), %bb.1, %z(i32), %bb.2"], "%q"),
            diamond([UNDEF], [PART, "%r:_(i32) = G_XOR %q, %q"], "%r"), USES),
    "loop": (loop([], [], [], "%z"), loop([UNDEF], [], ["%t:_(i32) = G_XOR %n, %u"], "%t"), AGAIN),
}


def module(side):
    text = HEAD + "".join(f"  define void @{name}() #0 {{\n    unreachable\n  }}\n" for name in CASES) + TAIL
    for name, case in CASES.items():
        lines = list(case[side])
        live = [line.split("COPY ")[1] for line in lines if "= COPY $" in line]
        if live:
            lines.insert(2 if lines[1].startswith("successors") else 1, "liveins: " + ", ".join(live))
        body = "".join(("  " if line.startswith("bb.") else "    ") + line + "\n" for line in lines)
        text += f"---\nname: {name}\ntracksRegLiveness: true\nbody: |\n{body}...\n"
    return text


# The old side returns the low half of one G_ANYEXT two times. TargetOpcodes.def: each use of an IMPLICIT_DEF register "may
# observe a different value".
PAD = ["%pad:fpr128 = IMPLICIT_DEF"]
INSERT = "%{}:fpr128 = INSERT_SUBREG %{}, %a, %subreg.bsub"
BYTES = {
    "two_uses": ([*PAD, INSERT.format("q", "pad"), INSERT.format("r", "pad")], "q", "r", "%1 has undefined bytes, and they have more than one use"),
    "result_twice": ([*PAD, INSERT.format("q", "pad")], "q", "q", "%2 has undefined bytes, and they have more than one use"),
    "two_definitions": ([*PAD, "%pad2:fpr128 = IMPLICIT_DEF", INSERT.format("q", "pad"), INSERT.format("r", "pad2")], "q", "r", R),
}


def selection(new):
    text = '--- |\n  target triple = "aarch64"\n' + "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in BYTES)
    text += '  attributes #0 = { "target-features"="-fullfp16" }\n...\n'
    for name, (lines, low, high, _) in BYTES.items():
        if new:
            body = ["%a:fpr8 = COPY $b0", *lines, f"%c:fpr16 = COPY %{low}.hsub", f"%d:fpr16 = COPY %{high}.hsub"]
        else:
            body = ["%a:fpr(i8) = COPY $b0", "%c:fpr(i16) = G_ANYEXT %a(i8)", "%d:fpr(i16) = COPY %c(i16)"]
        body += ["$h0 = COPY %c", "$h1 = COPY %d", "RET_ReallyLR implicit $h0, implicit $h1"]
        text += (f"---\nname: {name}\nlegalized: true\nregBankSelected: true\n{'selected: true' + chr(10) if new else ''}"
                 "tracksRegLiveness: true\nbody: |\n  bb.0:\n    liveins: $b0\n" + "".join(f"    {line}\n" for line in body) + "...\n")
    return text


def run(*args, code):
    result = subprocess.run([gm, *args], capture_output=True, text=True)
    assert result.returncode == code, (args, result.returncode, result.stdout[:3000], result.stderr[:3000])
    return json.loads(result.stdout)


def check(out, sides, wants, *options):
    files = [Path(f"{out}-{side}.mir") for side in (0, 1)]
    for path, text in zip(files, sides):
        path.write_text(text)
    rows = run("diff", *files, "--forward", "--strict-ci", *options, "--output", out, code=4)["runs"][0]["functions"]
    assert set(rows) == set(wants)
    for name, want in wants.items():
        row = rows[name]
        if want in (P, R):
            assert (row["status"], row["scope"]) == (want, "Function"), (name, row)
        else:
            assert row["status"] == S and "claim" not in row and row["reason"].endswith(want), (name, row)


# The case "copied" with a virtual interface, and the same functions without an undefined value. The G_IMPLICIT_DEF of an input
# is a register with a value.
INPUTS = [f"%{name}:_(i32) = G_IMPLICIT_DEF" for name in "xyz"] + PAIR[2:]
ENDS = [[f"%r:_({V}) = G_SHL %a, %k"], PARTS[:-len(RESULT)]]
ADDED = {"copied": ([WIDE, f"%a:_({V}) = G_ADD %n, %u"], S, COPIES), "defined": ([f"%a:_({V}) = G_ADD %n, %k"], P, "")}


def check_interface():
    files = [Path(f"{interface}-{side}.mir") for side in (0, 1)]
    for path, end in zip(files, ENDS):
        path.write_text("".join(f"---\nname: {name}\nbody: |\n" + "".join(f"  {line}\n" for line in one(
            *INPUTS, *body, *end, "%e0:_(i32), %e1:_(i32) = G_UNMERGE_VALUES %r", "FAKE_USE %e0")) + "...\n"
            for name, (body, _, _) in ADDED.items()))
    header = Path(f"{interface}.txt")
    header.write_text("inputs %x:_(i32), %y:_(i32), %z:_(i32)\nret i32\n")
    report = run("diff", *files, "--interface", header, "--forward", "--strict-ci", "--output", interface, code=3)
    rows = report["runs"][0]["functions"]
    for name, (_, want, reason) in ADDED.items():
        assert rows[name]["status"] == want and rows[name].get("reason", "").endswith(reason), (name, rows[name])


# A lane that two G_FREEZE read, and a tail that two operations read.
LANES = """%x:_(<2 x i32>) = G_IMPLICIT_DEF
%v:_(<2 x i32>) = G_FREEZE %x
%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %v
ret %a, %b
"""
SPLAT = """%x:_(i32) = G_IMPLICIT_DEF
%s:_(<2 x i32>) = G_BUILD_VECTOR %x, %x
%v:_(<2 x i32>) = G_FREEZE %s
%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %v
ret %a, %b
"""
APART = SPLAT.replace("%s:_", "%y:_(i32) = G_IMPLICIT_DEF\n%s:_").replace("%x, %x", "%x, %y")
REWRITES = {"splat": (LANES, SPLAT, S), "apart": (LANES, APART, P)}


def check_rewrites():
    files = [Path(f"undefined-{name}.mir") for name in REWRITES]
    for path, (old, new, _) in zip(files, REWRITES.values()):
        path.write_text(old + "=>\n" + new)
    results = run("verify", *files, "--equiv", "--output", rewrites, code=0)["results"]
    for row, (name, (_, _, want)) in zip(results, REWRITES.items(), strict=True):
        assert row["status"] == want, (name, row)
        assert (row["replay"] == "ACCEPTED") if want == P else "register without a value" in row["reason"] or "undefined" in row["reason"], row


if __name__ == "__main__" and sys.argv[1] == "prove":
    check(generic, [module(side) for side in (0, 1)], {name: case[2] for name, case in CASES.items()})
    check(selected, [selection(new) for new in (False, True)], {name: case[3] for name, case in BYTES.items()})
    check_interface()
    check_rewrites()
if __name__ == "__main__" and sys.argv[1] == "replay":
    for evidence in (generic, selected, interface, rewrites):
        assert run("replay", "--strict", "--evidence", evidence, code=0)["status"] == "ACCEPTED", evidence
