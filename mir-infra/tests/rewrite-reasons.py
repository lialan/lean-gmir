"""Check the status and the reason of each rejected rewrite file."""
import json
from pathlib import Path
import subprocess
import sys

gmir = Path(".lake/build/bin/gmir").resolve()
directory = Path("reasons")
examples = Path(__file__).resolve().parents[2] / "examples"


def both(body):
    return body + "=>\n" + body


def statements(source, output, guard=("true",)):
    return json.dumps(dict(inputs=[["%x", 32], ["%b", 8]], guard=guard, source=source, target=[],
                           outputs=[[output, "%x"]]))


def bad_cast(side):
    # The two adds share one canonical node. The bad cast keeps its original position.
    add = ["%a", "G_ADD", [32], ["%x", "%x"]]
    rule = dict(inputs=[["%x", 32], ["%b", 8]], guard=["true"], source=[add], target=[add])
    rule[side].append(["%c", "G_TRUNC", [32], ["%b"]])
    pair = ["%c", "%x"] if side == "source" else ["%x", "%c"]
    return (json.dumps(dict(rule, outputs=[["%a", "%a"], pair])), "INVALID_INPUT",
            f"invalid cast widths: G_TRUNC with operand width 8 and result width 32 in {side} statement 2")


def classes(ty, fact):
    """A class fact on a type that names no IEEE format."""
    return (f"inputs %x:_({ty})\npre {fact}\nret %x\n=>\nret %x\n", "UNSUPPORTED",
            f"unsupported floating-point class fact on %x: type {ty} does not name an IEEE format, expected f16, f32 "
            f"or f64 at line 2: pre {fact}")


def chain(count):
    lines = "".join(f"%a{k}:_(i32) = G_ADD %{f'a{k - 1}' if k else 'x'}, i32 1\n" for k in range(count))
    return f"inputs %x:_(i32)\n\n{lines}ret %a{count - 1}\n=>\nret %x\n"


def many(count):
    names = [f"%x{k}" for k in range(count)]
    return f"inputs {', '.join(name + ':_(i8)' for name in names)}\n" + both(f"ret {', '.join(names)}\n")


# Name: (text, status, reason).
cases = {
    # LLVM requires the immediate of these opcodes. No register replaces it.
    "vscale": (both("%r:_(i64) = G_VSCALE i64 1\nret %r\n"), "UNSUPPORTED",
               "unsupported rewrite operation G_VSCALE with result type i64 at line 1"),
    "step": (both("%r:_(<vscale x 2 x i64>) = G_STEP_VECTOR i64 1\nret %r\n"), "UNSUPPORTED",
             "unsupported rewrite operation G_STEP_VECTOR with result type <vscale x 2 x i64> at line 1"),
    # The reason names the tool that stopped and its last diagnostic.
    "vscale-register": (both("%r:_(i64) = G_VSCALE %x(i64)\nret %r\n"), "INVALID_INPUT",
                        "subprocess failed: mir-llc stopped (Aborted): G_VSCALE operand must be cimm "
                        "at line 1: %r:_(i64) = G_VSCALE %x(i64)"),
    "step-zero": (both("%r:_(<vscale x 2 x i64>) = G_STEP_VECTOR i64 0\nret %r\n"), "INVALID_INPUT",
                  "subprocess failed: mir-llc stopped (Aborted): step must be > 0 "
                  "at line 1: %r:_(<vscale x 2 x i64>) = G_STEP_VECTOR i64 0"),
    "truncate": (both("%r:_(s32) = G_TRUNC %x(s32)\nret %r\n"), "INVALID_INPUT",
                 "subprocess failed: mir-llc stopped (Aborted): Generic truncate has destination type "
                 "no smaller than source at line 1: %r:_(s32) = G_TRUNC %x(s32)"),
    # A memory operand is no analysis fact, also on the target side.
    "load": (both("%v:_(s32) = G_LOAD %p(p0) :: (load (s32))\nret %v\n"), "UNSUPPORTED",
             "unsupported rewrite effect G_LOAD at line 1: %v:_(s32) = G_LOAD %p(p0) :: (load (s32))"),
    "load-target": ("ret %x(s32)\n=>\n%v:_(s32) = G_LOAD %p :: (load (s32) from %ir.q, align 4)\nret %v\n",
                    "UNSUPPORTED", "unsupported rewrite effect G_LOAD at line 3: "
                    "%v:_(s32) = G_LOAD %p :: (load (s32) from %ir.q, align 4)"),
    "store": (both("G_STORE %v(s32), %p(p0) :: (store (s32))\nret %v\n"), "UNSUPPORTED",
              "unsupported rewrite effect G_STORE at line 1: G_STORE %v(s32), %p(p0) :: (store (s32))"),
    "atomic": (both("%r:_(s32) = nofpexcept G_ATOMICRMW_FADD %p(p0), %v(s32) :: (load store (s32))\nret %r\n"),
               "UNSUPPORTED", "unsupported rewrite effect G_ATOMICRMW_FADD at line 1: %r:_(s32) = nofpexcept "
               "G_ATOMICRMW_FADD %p(p0), %v(s32) :: (load store (s32))"),
    "json-load": (statements([["%s", "G_LOAD", [32], ["%x"]]], "%s"), "UNSUPPORTED",
                  "unsupported rewrite effect G_LOAD in source statement 1"),
    # The reader accepts no fact on the target side.
    "target-fact": ("ret %x(i8)\n=>\n%r:_(i8) = G_ADD %x KnownBits:00000000, i8 0\nret %r\n", "INVALID_INPUT",
                    "analysis requires a source live-in: the target side has the fact 'KnownBits:00000000' "
                    "for %x at line 3: %r:_(i8) = G_ADD %x KnownBits:00000000, i8 0"),
    # The Lean decoder answers "unsupported", "cast", "select" and "arity".
    "unsupported": (both("%r:_(f32) = G_FADD %x(f32), %y(f32)\nret %r\n"), "UNSUPPORTED",
                    "no scalar semantics: G_FADD with operand types f32, f32 and result type f32 at line 1"),
    "cast": (both("%r:_(f32) = G_FSQRT %x(f32)\nret %r\n"), "UNSUPPORTED",
             "no scalar semantics: G_FSQRT with operand type f32 and result type f32 at line 1"),
    "cast-width": (statements([["%s", "G_TRUNC", [32], ["%b"]]], "%s"), "INVALID_INPUT",
                   "invalid cast widths: G_TRUNC with operand width 8 and result width 32 in source statement 1"),
    "cast-source": bad_cast("source"),
    "cast-target": bad_cast("target"),
    "select": (both("; comment\n%r:_(f32) = G_FMA %x(f32), %y(f32), %z(f32)\nret %r\n"), "UNSUPPORTED",
               "no scalar semantics: G_FMA with operand types f32, f32, f32 and result type f32 at line 2"),
    "arity": (statements([["%s", "G_ADD", [32], ["%x"] * 4]], "%s"), "INVALID_INPUT",
              "invalid operand count 4, expected 2: G_ADD with operand widths 32, 32, 32, 32 "
              "and result width 32 in source statement 1"),
    # The decoder knows these opcodes. Only the count or the width is wrong. A wrong count is an error in the file.
    "select-operands": (statements([["%s", "G_SELECT", [32], ["%x"] * 2]], "%s"), "INVALID_INPUT",
                        "invalid operand count 2, expected 3: G_SELECT with operand widths 32, 32 "
                        "and result width 32 in source statement 1"),
    "result-count": (statements([["%s", "G_UADDO", [32], ["%x"] * 2]], "%s"), "INVALID_INPUT",
                     "invalid result count 1, expected 2: G_UADDO with operand widths 32, 32 "
                     "and result width 32 in source statement 1"),
    "conversion-width": (both("%r:_(f32) = G_SITOFP %x(i128)\nret %r\n"), "UNSUPPORTED",
                         "unsupported operand or result width: G_SITOFP with operand type i128 "
                         "and result type f32 at line 1"),
    "divisor": ("inputs %x:_(i32), %y:_(i32)\n%r:_(i32) = G_UDIV %x, %y\nret %r\n=>\nret %x\n", "UNSUPPORTED",
                "unsupported divisor: G_UDIV with operand types i32, i32 and result type i32 at line 2"),
    "guard": ("inputs %x:_(i8)\npre %x nonzero\npre signbits(%x, 9)\nret %x\n=>\nret %x\n", "INVALID_INPUT",
              "invalid sign bit count at line 3: pre signbits(%x, 9)"),
    # These files are well formed, but they are over a limit of the tool.
    "operations": (chain(65), "UNSUPPORTED", "too many instructions: the maximum is 64 scalar operations on both sides"),
    "inputs": (many(17), "UNSUPPORTED", "too many inputs or results: the maximum is 16 inputs and 64 results"),
    "width": (both("%r:_(i300) = G_ADD %x(i300), %y(i300)\nret %r\n"), "UNSUPPORTED",
              "scalar width 300, the maximum is 256 at line 1: %r:_(i300) = G_ADD %x(i300), %y(i300)"),
    "zero-width": (both("%r:_(i0) = G_ADD %x(i0), %y(i0)\nret %r\n"), "INVALID_INPUT",
                   "invalid scalar width 0 at line 1: %r:_(i0) = G_ADD %x(i0), %y(i0)"),
    "text": ("ret %x(s32)\n=>\nret %x\n;" + " " * 262144, "UNSUPPORTED", "rewrite too large: the maximum is 262144 bytes"),
    "json-text": (statements([], "%x") + " " * 65536, "UNSUPPORTED",
                  "rewrite too large: the maximum is 65536 bytes for the JSON form"),
    "json-results": (json.dumps(dict(inputs=[["%x", 65]], guard=["true"], source=[["%m", "G_UNMERGE_VALUES", [1] * 65, ["%x"]]],
                                     target=[], outputs=[["%m.0", ["lit", 1, "0"]]])), "UNSUPPORTED",
                     "too many registers: the maximum is 64 in one instruction: G_UNMERGE_VALUES in source statement 1"),
    # An unknown name is an error in the file and not a limit.
    "value-fact": ("ret %x(i32) NewFact:1\n=>\nret %x\n", "INVALID_INPUT",
                   "unsupported value fact NewFact at line 1: ret %x(i32) NewFact:1"),
    "guard-name": ("inputs %x:_(i8)\npre frob(%x, 1)\nret %x\n=>\nret %x\n", "INVALID_INPUT",
                   "unsupported guard frob at line 2: pre frob(%x, 1)"),
    "flag-twice": (both("%r:_(i8) = nuw nuw G_ADD %x(i8), %y(i8)\nret %r\n"), "INVALID_INPUT",
                   "duplicate or malformed flag nuw at line 1: %r:_(i8) = nuw nuw G_ADD %x(i8), %y(i8)"),
    # LLVM accepts each flag and each predicate on each opcode, and a combine can copy the flags of an instruction to
    # another opcode (CombinerHelper::applyFoldBinOpIntoSelect). So these files are correct, but they have no model.
    "flag-pointer": (both("%r:_(i8) = inbounds G_ADD %x(i8), %y(i8)\nret %r\n"), "UNSUPPORTED",
                     "unsupported standalone flags on G_ADD with operand types i8, i8 and result type i8 at line 1"),
    "flag-vector": (both("%r:_(<2 x i8>) = exact G_ADD %x(<2 x i8>), %y(<2 x i8>)\nret %r\n"), "UNSUPPORTED",
                    "unsupported standalone flags on G_ADD with operand types <2 x i8>, <2 x i8> and result type <2 x i8> at line 1"),
    "flag-target": ("ret %x(i8)\n=>\n%r:_(i16) = nneg G_SEXT %x(i8)\n%t:_(i8) = G_TRUNC %r\nret %t\n", "UNSUPPORTED",
                    "unsupported standalone flags on G_SEXT with operand type i8 and result type i16 at line 3"),
    "flag-select": ("inputs %c:_(i1), %x:_(i8), %y:_(i8)\n"
                    "%r:_(i8) = G_SELECT %c, %x, %y\nret %r\n=>\n%r:_(i8) = nuw nsw G_SELECT %c, %x, %y\nret %r\n", "UNSUPPORTED",
                    "unsupported standalone flags on G_SELECT with operand types i1, i8, i8 and result type i8 at line 5"),
    "flag-median": ("%r:_(i32) = G_AMDGPU_SMED3 %x(i32), %y(i32), %z(i32)\nret %r\n=>\n"
                    "%r:_(i32) = nsw G_AMDGPU_SMED3 %x(i32), %y(i32), %z(i32)\nret %r\n", "UNSUPPORTED",
                    "unsupported standalone flags on G_AMDGPU_SMED3 with operand types i32, i32, i32 and result type i32 at line 4"),
    # No model reads these two flags (modeledFlags in ScalarOps.cpp).
    "flag-or": ("%r:_(i32) = G_OR %x(i32), i32 2143289344\nret %r\n=>\n"
                "%r:_(i32) = nnan G_OR %x(i32), i32 2143289344\nret %r\n", "UNSUPPORTED",
                "unsupported standalone flags on G_OR with operand types i32, i32 and result type i32 at line 4"),
    "flag-or-old": ("%r:_(i32) = nnan G_OR %x(i32), %y(i32)\nret %r\n=>\n%r:_(i32) = G_OR %y(i32), %x(i32)\nret %r\n", "UNSUPPORTED",
                    "unsupported standalone flags on G_OR with operand types i32, i32 and result type i32 at line 1"),
    "flag-select-exact": ("inputs %c:_(i1), %x:_(i8), %y:_(i8)\n"
                          "%r:_(i8) = G_SELECT %c, %x, %y\nret %r\n=>\n%r:_(i8) = exact G_SELECT %c, %x, %y\nret %r\n", "UNSUPPORTED",
                          "unsupported standalone flags on G_SELECT with operand types i1, i8, i8 and result type i8 at line 5"),
    # LLVM accepts s16 here. It does not say if the value is an IEEE half or a bfloat.
    "format-half": (both("%r:_(s16) = G_FADD %x(s16), %y(s16)\nret %r\n"), "UNSUPPORTED",
                    "a 16-bit floating-point value in a rewrite needs the type f16 and not s16: G_FADD with operand types s16, s16 and "
                    "result type s16 at line 1"),
    "predicate-float": ("inputs %x:_(i8), %y:_(i8)\n" + both("%r:_(i1) = G_ICMP floatpred(oeq), %x(i8), %y\nret %r\n"), "UNSUPPORTED",
                        "unsupported predicate of the other kind on G_ICMP with operand types i8, i8 and result type i1 at line 2"),
    "predicate-integer": ("inputs %x:_(f32), %y:_(f32)\n" + both("%r:_(i1) = G_FCMP intpred(eq), %x(f32), %y\nret %r\n"), "UNSUPPORTED",
                          "unsupported predicate of the other kind on G_FCMP with operand types f32, f32 and result type i1 at line 2"),
    # No scalar type of LLVM has this width.
    "width-llvm": (both("%r:_(i70000) = G_ADD %x(i70000), %y(i70000)\nret %r\n"), "INVALID_INPUT",
                   "invalid scalar width 70000 at line 1: %r:_(i70000) = G_ADD %x(i70000), %y(i70000)"),
    "json-opcode": (statements([["%s", "G_FOO", [32], ["%x"] * 2]], "%s"), "INVALID_INPUT",
                    "unknown operation G_FOO in source statement 1"),
    "json-target-opcode": (statements([["%s", "G_AMDGPU_FOO", [32], ["%x"] * 2]], "%s"), "INVALID_INPUT",
                           "unknown operation G_AMDGPU_FOO in source statement 1"),
    "json-plain-opcode": (statements([["%s", "FOO", [32], ["%x"] * 2]], "%s"), "INVALID_INPUT",
                          "unknown operation FOO in source statement 1"),
    # AArch64 has this opcode.
    "json-zip": (statements([["%s", "G_ZIP1", [32], ["%x"] * 2]], "%s"), "UNSUPPORTED",
                 "no scalar semantics: G_ZIP1 with operand widths 32, 32 and result width 32 in source statement 1"),
    "json-predicate": (statements([["%s", "G_ICMP:foo", [1], ["%x"] * 2]], "%s"), "INVALID_INPUT",
                       "unknown predicate in G_ICMP:foo in source statement 1"),
    "json-width": (statements([["%s", "G_ADD", [70000], ["%x"] * 2]], "%s"), "INVALID_INPUT",
                   "invalid width 70000: G_ADD in source statement 1"),
    "json-cast": (statements([["%s", "G_FSQRT", [32], ["%x"]]], "%s"), "UNSUPPORTED",
                  "no scalar semantics: G_FSQRT with operand width 32 and result width 32 in source statement 1"),
    # A bfloat infinity is 0x7f80. The class test in Lean reads 16 bits as IEEE half, where 0x7f80 is a NaN.
    "class-bfloat": ("inputs %x:_(bf16)\npre fpclasses(%x, 516)\n%b:_(i16) = G_BITCAST %x(bf16)\n"
                     "%m:_(i16) = G_AND %b, i16 0x7fff\n%r:_(i1) = G_ICMP intpred(eq), %m(i16), i16 0x7f80\nret %r\n"
                     "=>\n%r:_(i1) = G_CONSTANT i1 true\nret %r\n", *classes("bf16", "fpclasses(%x, 516)")[1:]),
    "class-untyped": classes("s16", "%x FPClasses:(inf)"),
    "class-integer": classes("i32", "fpclasses(%x, 516)"),
    "class-lanes": classes("<2 x bf16>", "%x(<2 x bf16>) FPClasses:(nan inf)"),
    "class-json": (json.dumps(dict(inputs=[["%x", 16]], guard=["fpclasses", "%x", 516], source=[], target=[],
                                   outputs=[["%x", "%x"]])), "UNSUPPORTED",
                   "fp-format-unknown: JSON does not distinguish f16 from bf16 in the guard"),
    # Parse errors have the line of the user's file, also after a literal.
    "assignment": ("%r:_(s32) = G_ADD %x(s32), i32 1\n; comment\nfoo bar ; tail\nret %r\n=>\nret %x\n",
                   "INVALID_INPUT", "expected assignment or ret at line 3: foo bar"),
    "register": ("inputs %x:_(s32)\n%0:gpr(s32) = COPY %x\nret %0\n=>\nret %x\n", "INVALID_INPUT",
                 "expected typed register instead of '%0:gpr(s32)' at line 2: %0:gpr(s32) = COPY %x"),
    "opcode": (both("%r:_(s32) = G_FOO %x(s32)\nret %r\n"), "INVALID_INPUT",
               "invalid MIR rewrite: unknown machine instruction name 'G_FOO' at line 1: "
               "%r:_(s32) = G_FOO %x(s32)"),
    # LLVM has this opcode only for AArch64. Its verifier counts the operands and does not read the types.
    "multiply-types": (both("%r:_(s32) = G_UMULL %x(s16), %y(s16)\nret %r\n"), "UNSUPPORTED",
                       "unsupported types of G_UMULL (the model needs iN operands and an i2N result with as many "
                       "lanes) at line 1: %r:_(s32) = G_UMULL %x(s16), %y(s16)"),
    "multiply-operands": (both("%r:_(i32) = G_SMULL %x(i16)\nret %r\n"), "INVALID_INPUT",
                          "expected two widening multiply operands at line 1: %r:_(i32) = G_SMULL %x(i16)"),
    # A reason has no path of a temporary file, because replay compares it.
    "interleave": ((examples / "st2.mir").read_text().replace(", %p\n", ", %v\n"), "INVALID_INPUT",
                   "invalid AArch64 MIR: Cannot determine class/bank of virtual register v in function 'side1'"),
    "no-target": ("ret %x(s32)\n", "INVALID_INPUT", "rewrite result mismatch: missing => and target side"),
    "results": ("ret %x(s32)\n=>\nret %x, %x\n", "INVALID_INPUT",
                "rewrite result mismatch: number of results is 1 in the source and 2 in the target"),
    # Blank lines before a closed form count.
    "policy": ("\n  \npolicy splat i8 1 == 1\n=> maybe\n", "UNSUPPORTED",
               "unsupported or mismatched policy projection at line 3: policy splat i8 1 == 1"),
    "target": ("target foo bar\nret %x(s32)\n=>\nret %x\n", "UNSUPPORTED", "unsupported target foo bar"),
}
# The function path can decide these files. Only "check" gives the reason of the rewrite path for them.
checked = {name: cases.pop(name) for name in ("unsupported", "cast", "select", "conversion-width", "divisor")}
paths = [Path(f"reason-{name}.mir") for name in cases]


def run(*args, code):
    p = subprocess.run([gmir, *args], capture_output=True, text=True)
    assert p.returncode == code, (args, p.returncode, p.stdout, p.stderr)
    if p.stdout:
        return json.loads(p.stdout)
    # `prove` writes an invalid input only to the diagnostics on stderr.
    record, = (line for line in p.stderr.splitlines() if line.startswith("mir-diagnostic: "))
    return json.loads(record.removeprefix("mir-diagnostic: "))


if sys.argv[1] == "prove":
    for path, (text, _, _) in zip(paths, cases.values(), strict=True):
        path.write_text(text)
    rows = run("verify", *paths, "--output", directory, code=2)["results"]
    for row, (name, (_, status, reason)) in zip(rows, cases.items(), strict=True):
        assert (row["status"], row["reason"]) == (status, reason), (name, row)
    # The commands for one file give the same answer.
    for name in ("vscale", "load", "assignment"):
        _, status, reason = cases[name]
        for command in ("check", "prove"):
            answer = run(command, f"reason-{name}.mir", code=3 if status == "UNSUPPORTED" else 2)
            assert (answer.get("status", answer.get("code")), answer["reason"]) == (status, reason), (command, answer)
    for name, (text, status, reason) in checked.items():
        path = Path(f"reason-{name}.mir")
        path.write_text(text)
        answer = run("check", path, code=3 if status == "UNSUPPORTED" else 2)
        assert (answer.get("status", answer.get("code")), answer["reason"]) == (status, reason), (name, answer)
    # Only the scratch directory of this run is removed from a reason. A directory of the user can have a similar name.
    missing = Path("gmir-native-user/missing.mir").resolve()
    assert run("check", missing, code=2)["reason"] == f"cannot open {missing}: No such file or directory"
    # Evaluation should blame the original target line after expanding both literals.
    Path("division.mir").write_text("inputs %x:_(i32), %y:_(i32)\n%a:_(i32) = G_ADD %x, i32 1\nret %a\n"
                                    "=>\n%b:_(i32) = G_ADD %x, i32 1\n%c:_(i32) = G_UDIV %b, %y\nret %c\n")
    Path("division.json").write_text(json.dumps({"%x": "00000001", "%y": "00000002"}))
    answer = run("eval", "division.mir", "--inputs", "division.json", code=3)
    assert answer == {"status": "UNSUPPORTED",
                      "reason": "unsupported divisor: G_UDIV with operand types i32, i32 and result type i32 at line 6"}
    # An annotation needs no memory model. It accepts an access that a proof rejects.
    facts = f"%p KnownBits:{'?' * 63}0 SignBits:1 IsKnownNeverZero:0"
    Path("access.txt").write_text(f"name: @f\n  {facts.replace('%p', '%p:_', 1)}\n")
    access = both("%v:_(s32) = G_ZEXTLOAD\t%p(p0) :: (load (s8))\nret %v\n")
    Path("access.mir").write_text("inputs %p:_(p0)\n" + access)
    p = subprocess.run([gmir, "analyze", "access.txt", "--rewrite", "access.mir"], capture_output=True, text=True)
    assert p.returncode == 0 and p.stdout == f"inputs %p:_(p0)\npre {facts}\n{access}", (p.stdout, p.stderr)
else:
    # Strict replay repeats each rejection and compares its reason.
    answer = run("replay", "--strict", "--evidence", directory, code=0)
    assert answer["status"] == "ACCEPTED" and answer["summary"]["proven"] == 0, answer
