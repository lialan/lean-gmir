"""Check functions with integer operations and with more than one block, with fixed function pairs."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"

HEAD = '''--- |
  target triple = "amdgcn-amd-amdhsa"
'''
ENTRY = ["%x:_(s64) = COPY $vgpr0_vgpr1", "%y:_(s64) = COPY $vgpr2_vgpr3", "%c:_(s32) = COPY $vgpr4", "%zero:_(s32) = G_CONSTANT i32 0"]
TEST = "%t:_(s1) = G_ICMP intpred(eq), %c(s32), %zero"
WIDE = ["%s:_(s64) = G_ADD %x, %y"]


def halves(high="%yh"):
    """The legalizer makes this form of an addition with 64 bits."""
    return ["%xl:_(s32), %xh:_(s32) = G_UNMERGE_VALUES %x(s64)", "%yl:_(s32), %yh:_(s32) = G_UNMERGE_VALUES %y(s64)",
            "%sl:_(s32), %o:_(s1) = G_UADDO %xl, %yl", f"%sh:_(s32), %p:_(s1) = G_UADDE %xh, {high}, %o",
            "%s:_(s64) = G_MERGE_VALUES %sl(s32), %sh(s32)"]


def diamond(test=TEST, left=WIDE, right=("%d:_(s64) = G_XOR %x, %y",), phi="%s(s64), %bb.1, %d(s64), %bb.2",
            end=("$vgpr0_vgpr1 = COPY %r(s64)", "S_ENDPGM 0, implicit $vgpr0_vgpr1"), jump="G_BR %bb.3"):
    return ["bb.0:", "successors: %bb.1, %bb.2", "liveins: $vgpr0_vgpr1, $vgpr2_vgpr3, $vgpr4", *ENTRY, test,
            "G_BRCOND %t(s1), %bb.2", "G_BR %bb.1", "bb.1:", "successors: %bb.3", *left, jump,
            "bb.2:", "successors: %bb.3", *right, "G_BR %bb.3", "bb.3:", f"%r:_(s64) = G_PHI {phi}", *end]


def straight(*end, test=TEST, first=()):
    return ["bb.0:", "successors: %bb.1", "liveins: $vgpr0_vgpr1, $vgpr2_vgpr3, $vgpr4", *ENTRY, *first, test,
            "G_BRCOND %t(s1), %bb.1", "bb.1:", *end]


def open_middle(left):
    """The block bb.1 has no successor and no return."""
    lines = diamond(left=left, jump="", phi="%d(s64), %bb.2")
    # Without this line the parser adds the next block as the successor.
    lines[lines.index("bb.1:") + 1] = "successors:"
    return lines


def loop(step):
    return ["bb.0:", "successors: %bb.1", "liveins: $vgpr0_vgpr1, $vgpr2_vgpr3, $vgpr4", *ENTRY, TEST, "bb.1:",
            "successors: %bb.1, %bb.2", "%r:_(s64) = G_PHI %x(s64), %bb.0, %s(s64), %bb.1", *step,
            "G_BRCOND %t(s1), %bb.1", "bb.2:", "$vgpr0_vgpr1 = COPY %r(s64)", "S_ENDPGM 0, implicit $vgpr0_vgpr1"]


WRITE = ["%s:_(s64) = G_ADD %x, %y", "$vgpr0_vgpr1 = COPY %s(s64)"]
SPLIT = [*halves(), "$vgpr0_vgpr1 = COPY %s(s64)"]
READ = ["$vgpr0_vgpr1 = COPY %s(s64)"]
FLOAT = ["%f:_(f32) = COPY $vgpr4", "%a:_(f32) = G_FADD %f, %f"]
DOUBLE = ["$vgpr5 = COPY %a(f32)"]
RESULT = "$vgpr0_vgpr1 = COPY %r(s64)"
# The phi tests of LLVM have this exit. The result is not an operand of the branch.
LEAVE = (RESULT, "S_SETPC_B64 undef $sgpr30_sgpr31")
USE = "S_SETPC_B64 undef $sgpr30_sgpr31, implicit %r(s64)"
# The block writes the two halves of the target.
PARTS = ("$sgpr30 = COPY %c(s32)", "$sgpr31 = COPY %c(s32)", "S_SETPC_B64 $sgpr30_sgpr31")


def go(value, register="$sgpr30_sgpr31"):
    """The target has a value."""
    return (RESULT, f"{register} = COPY {value}(s64)", f"S_SETPC_B64 {register}, implicit $vgpr0_vgpr1")


def uniform(lines):
    """The same function with its entry values in SGPRs. The target of the branch is one value for the wave."""
    return [line.replace("vgpr", "sgpr") if line.startswith("liveins") or "= COPY $" in line else line for line in lines]


def inside(left):
    """The branch has a successor, so it can go to a block of the function."""
    lines = diamond(left=left, end=LEAVE)
    lines.insert(lines.index("bb.3:") + 1, "successors: %bb.4")
    return [*lines, "bb.4:", "S_ENDPGM 0"]


# The two sides, the correct verdict, and the reason of UNSUPPORTED.
CASES = {
    # A rewrite in one block, and the PHI of its result.
    "split_arm": (diamond(), diamond(left=halves()), "PROVED", ""),
    # A later block reads a value of the block that a pass rewrites.
    "across": (straight(*READ, first=WIDE), straight(*READ, first=halves()), "PROVED", ""),
    "other_across": (straight(*READ, first=WIDE), straight(*READ, first=halves("%yl")), "REFUTED", ""),
    "split_last": (straight(*WRITE, "S_ENDPGM 0, implicit $vgpr0_vgpr1"), straight(*SPLIT, "S_ENDPGM 0, implicit $vgpr0_vgpr1"),
                    "PROVED", ""),
    # The end of the function is the exit, as for one block.
    "end_same": (straight(), straight(test="%t:_(s1) = G_ICMP intpred(eq), %zero(s32), %c"), "PROVED", ""),
    "end_write": (straight(*WRITE), straight(*SPLIT), "PROVED", ""),
    # A wrong change does not get a proof.
    "swapped_phi": (diamond(left=(), right=(), phi="%x(s64), %bb.1, %y(s64), %bb.2"),
                    diamond(left=(), right=(), phi="%y(s64), %bb.1, %x(s64), %bb.2"), "REFUTED", ""),
    # The MIR verifier accepts two entries for one predecessor. Two different values give the edge no one value.
    "phi_twice": (diamond(), diamond(left=halves(), phi="%s(s64), %bb.1, %d(s64), %bb.2, %s(s64), %bb.1"), "PROVED", ""),
    "phi_two_values": (diamond(), diamond(phi="%x(s64), %bb.1, %d(s64), %bb.2, %s(s64), %bb.1"), "UNSUPPORTED",
                       "a G_PHI with two values for one predecessor"),
    "other_condition": (diamond(), diamond(test=TEST.replace("(eq)", "(ne)")), "REFUTED", ""),
    "other_arm": (diamond(), diamond(left=halves("%yl")), "REFUTED", ""),
    "other_end": (straight(*WRITE), straight(*SPLIT[:-1], "$vgpr0_vgpr1 = COPY %x(s64)"), "REFUTED", ""),
    # The end of the function is also the exit of a function with floating-point operations.
    "float_dead": (straight(*DOUBLE, first=[*FLOAT, *WIDE]), straight(*DOUBLE, first=FLOAT), "PROVED", ""),
    "float_other": (straight(*DOUBLE, first=FLOAT), straight("$vgpr5 = COPY %f(f32)", first=FLOAT), "REFUTED", ""),
    # The same blocks with another exit, or with another output register.
    "return_for_end": (straight(), straight("S_ENDPGM 0"), "UNSUPPORTED", "different control flow or return registers"),
    "other_register": (straight(*WRITE), straight(*WRITE[:1], "$vgpr2_vgpr3 = COPY %s(s64)"), "UNSUPPORTED",
                       "different control flow or return registers"),
    # A block that is not the last one must have a successor.
    "open_middle": (open_middle(WIDE), open_middle(halves()), "UNSUPPORTED", "successors that differ from the branch"),
    # An indirect branch that leaves the function.
    "leave": (diamond(end=LEAVE), diamond(left=halves(), end=LEAVE), "PROVED", ""),
    "leave_value": (uniform(diamond(end=go("%x"))), uniform(diamond(left=halves(), end=go("%x"))), "PROVED", ""),
    "leave_vector_value": (diamond(end=go("%x")), diamond(left=halves(), end=go("%x")), "UNSUPPORTED",
                           "the uniform register SGPR30_SGPR31 gets a value that can be different in each lane: it depends on VGPR0_VGPR1"),
    "leave_operand": (diamond(end=(USE,)), diamond(left=halves(), end=(USE,)), "PROVED", ""),
    "leave_other_operand": (diamond(end=(USE,)), diamond(left=halves("%yl"), end=(USE,)), "REFUTED", ""),
    # The result is not an operand, but the code at the target can read it.
    "leave_other_path": (diamond(end=LEAVE), diamond(left=halves("%yl"), end=LEAVE), "REFUTED", ""),
    "leave_swapped_phi": (diamond(left=(), right=(), phi="%x(s64), %bb.1, %y(s64), %bb.2", end=LEAVE),
                          diamond(left=(), right=(), phi="%y(s64), %bb.1, %x(s64), %bb.2", end=LEAVE), "REFUTED", ""),
    # Another address in the target, or another register.
    "leave_other_value": (uniform(diamond(end=go("%x"))), uniform(diamond(end=go("%y"))), "REFUTED", ""),
    "leave_other_register": (diamond(end=go("%x")), diamond(end=go("%x", "$sgpr32_sgpr33")), "UNSUPPORTED",
                             "different control flow or return registers"),
    "leave_other_undef": (diamond(end=LEAVE), diamond(end=(RESULT, "S_SETPC_B64 undef $sgpr32_sgpr33")), "UNSUPPORTED",
                          "different control flow or return registers"),
    "leave_defined": (diamond(end=LEAVE), diamond(end=go("%x")), "UNSUPPORTED", "different control flow or return registers"),
    "leave_lost_result": (diamond(end=LEAVE), diamond(end=LEAVE[1:]), "UNSUPPORTED", "different control flow or return registers"),
    "leave_parts": (diamond(end=PARTS), diamond(left=halves(), end=PARTS), "UNSUPPORTED", "S_SETPC_B64: unsupported target"),
    "indirect": (inside(WIDE), inside(halves()), "UNSUPPORTED",
                 "S_SETPC_B64: an indirect branch without a resolved target"),
    # A loop is not in this model.
    "loop": (loop(["%s:_(s64) = G_ADD %r, %y"]), loop(["%s:_(s64) = G_ADD %y, %r"]), "UNSUPPORTED", ""),
}


def module(side):
    names = "".join(f"  define void @{name}() #0 {{\n    unreachable\n  }}\n" for name in CASES)
    return HEAD + names + '  attributes #0 = { "target-cpu"="gfx900" }\n...\n' + "".join(
        f"---\nname: {name}\ntracksRegLiveness: true\nbody: |\n" +
        "".join(("  " if line.startswith("bb.") else "    ") + line + "\n" for line in case[side]) + "...\n"
        for name, case in CASES.items())


if sys.argv[1] == "prove":
    paths = []
    for side in range(2):
        paths.append(Path(f"integer-blocks-{side}.mir"))
        paths[-1].write_text(module(side))
    result = subprocess.run([gm, "diff", *paths, "--forward", "--no-cache", "--output", "integer-blocks"], capture_output=True, text=True)
    assert result.stdout, (result.returncode, result.stderr)
    run, = json.loads(result.stdout)["runs"]
    bad = []
    for name, (_, _, verdict, reason) in CASES.items():
        row = run["functions"].get(name, {})
        if row.get("status") != verdict or reason not in row.get("reason", ""):
            bad.append((name, verdict, row.get("status"), row.get("reason")))
    assert not bad, bad
else:
    result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", "integer-blocks"]))
    assert result["status"] == "ACCEPTED", result
    assert result["summary"] == json.loads(Path("integer-blocks", "report.json").read_bytes())["summary"]
