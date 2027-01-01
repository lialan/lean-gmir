"""Check the AMDGPU lowerings of integer division and of conversions of 64-bit integers, for each input.

The positive tests are the outputs of the legalizer for one generic instruction. Each negative test changes one instruction of
such an output."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
PROVED, REFUTED, UNKNOWN = "PROVED", "REFUTED", "UNKNOWN"
RCP = "G_AMDGPU_RCP_IFLAG"
REGISTERS = {32: ("$vgpr0", "$vgpr1"), 64: ("$vgpr0_vgpr1", "$vgpr2_vgpr3")}


def function(name, width, lines, result, source="s"):
    """`lines` computes %r from %x and %y. `source` is the letter of their type."""
    size = 64 if width > 32 else 32
    regs = REGISTERS[size][: 2 if any("%y" in line for line in lines) else 1]
    out = REGISTERS[int(result[1:])][0]
    body = [f"%{n}:_({source}{size}) = COPY {reg}" for n, reg in zip("xy", regs)]
    body += [*lines, f"{out} = COPY %r({result})"]
    return f"---\nname: {name}\nbody: |\n  bb.0:\n    liveins: {', '.join(regs)}\n" + "".join(f"    {line}\n" for line in body) + "...\n"


def conversions():
    for sign, to_float, to_int in (("u", "G_UITOFP", "G_FPTOUI"), ("s", "G_SITOFP", "G_FPTOSI")):
        for size in (32, 64):
            yield f"{sign}64_f{size}", 64, [f"%r:_(f{size}) = {to_float} %x(s64)"], f"f{size}"
            yield f"f{size}_{sign}64", size, [f"%r:_(i64) = {to_int} %x(f{size})"], "i64", "f"
        yield f"{sign}64_f16", 64, [f"%h:_(f16) = {to_float} %x(s64)", "%r:_(s32) = G_ANYEXT %h(f16)"], "s32"
        yield f"{sign}33_f32", 64, ["%n:_(s33) = G_TRUNC %x(s64)", f"%r:_(f32) = {to_float} %n(s33)"], "f32"
        yield f"f32_{sign}33", 32, [f"%n:_(i33) = {to_int} %x(f32)", "%r:_(i64) = G_ANYEXT %n(i33)"], "i64", "f"


def divisions():
    for op in ("UDIV", "UREM", "SDIV", "SREM"):
        for width in (16, 32, 33, 64):
            size, name = 64 if width > 32 else 32, f"{op.lower()}_{width}"
            if width == size:
                yield name, width, [f"%r:_(s{size}) = G_{op} %x, %y"], f"s{size}"
            else:
                yield name, width, [f"%{n}:_(s{width}) = G_TRUNC %{v}(s{size})" for n, v in zip("ab", "xy")] + [
                    f"%d:_(s{width}) = G_{op} %a, %b", f"%r:_(s{size}) = G_ANYEXT %d(s{width})"], f"s{size}"


def words(*widths):
    return lambda: (case for case in divisions() if case[1] in widths)


# For each target: the functions without a proof. The CPU gfx900 has G_AMDGPU_MAD_U64_U32, and gfx600 has not.
# DEVICE_RESULT must have the value of UseDeviceReciprocal in mir-infra/gmir/ScalarOps.cpp. True: gfx1100 and gfx1201 have the exact
# result of the reciprocal instruction, and their lowerings of 32 bits are PROVED. False: each CPU has the set of 1 ulp, and the
# lowerings of 32 bits have no proof. gfx1150 is a CPU of the same generation without this result, so it is the same for both values.
DEVICE_RESULT = False
DIVISIONS_32 = {f"{op}_32" for op in ("udiv", "urem", "sdiv", "srem")}
DEVICES = ("amdgpu11.00", "amdgpu12.01") if DEVICE_RESULT else ()
OPEN_ON_DEVICE = set() if DEVICE_RESULT else DIVISIONS_32
NEEDS_DEVICE = (f"no proof because a division of 25 to 32 bits needs the device model of {RCP}, which is not in use for this CPU, "
                f"and no counterexample because the result of an approximate operation is not known: {RCP}")
CASES = {"amdgpu9.00": (lambda: (*conversions(), *divisions()), DIVISIONS_32), "amdgpu11.00": (divisions, OPEN_ON_DEVICE),
         "amdgpu12.01": (words(16, 32), OPEN_ON_DEVICE), "amdgpu11.50": (words(32), DIVISIONS_32), "amdgpu6.00": (words(64), set())}

# One changed instruction: target, function, old text, new text, the occurrence and the verdict. The search for a counterexample has
# no rule for the reciprocal, not even for the result of a device. So a changed division is UNKNOWN.
CHANGES = (
    ("amdgpu9.00", "u64_f32", "= G_UITOFP", "= G_SITOFP", 0, REFUTED),
    ("amdgpu9.00", "u64_f32", "i32 32", "i32 31", 0, REFUTED),
    ("amdgpu9.00", "s64_f32", "= G_SITOFP", "= G_UITOFP", 0, REFUTED),
    ("amdgpu9.00", "s64_f32", "= G_ADD", "= G_SUB", 0, REFUTED),
    ("amdgpu9.00", "s64_f16", "= G_SITOFP", "= G_UITOFP", 0, REFUTED),
    ("amdgpu9.00", "s33_f32", "= G_SITOFP", "= G_UITOFP", 0, REFUTED),
    ("amdgpu9.00", "s64_f64", "= G_SITOFP", "= G_UITOFP", 0, REFUTED),
    ("amdgpu9.00", "u64_f64", "= G_UITOFP", "= G_SITOFP", 1, REFUTED),
    ("amdgpu9.00", "f32_u64", "= G_FFLOOR", "= G_FCEIL", 0, REFUTED),
    ("amdgpu9.00", "f32_s64", "= G_FFLOOR", "= G_FCEIL", 0, REFUTED),
    ("amdgpu9.00", "f32_s64", "= G_USUBO", "= G_UADDO", 0, REFUTED),
    ("amdgpu9.00", "f64_s64", "= G_FPTOSI", "= G_FPTOUI", 0, REFUTED),
    ("amdgpu9.00", "f64_u64", "= G_FFLOOR", "= G_FCEIL", 0, REFUTED),
    ("amdgpu9.00", "udiv_16", "intpred(uge)", "intpred(ugt)", 0, UNKNOWN),
    ("amdgpu9.00", "udiv_64", "= G_UADDE", "= G_USUBE", 0, UNKNOWN),
    ("amdgpu9.00", "srem_64", "= G_XOR", "= G_OR", 0, UNKNOWN),
    ("amdgpu11.00", "udiv_16", "intpred(uge)", "intpred(ugt)", 0, UNKNOWN),
    ("amdgpu11.00", "udiv_32", "intpred(uge)", "intpred(ugt)", 0, UNKNOWN),
    ("amdgpu11.00", "udiv_32", "f0x4F7FFFFE", "f0x4F800000", 0, UNKNOWN),
    ("amdgpu11.00", "srem_32", "= G_XOR", "= G_OR", 0, UNKNOWN),
    ("amdgpu11.00", "udiv_32", "i32 1\n", "i32 0\n", 0, UNKNOWN),
    ("amdgpu12.01", "urem_32", "intpred(uge)", "intpred(ugt)", 1, UNKNOWN),
    ("amdgpu11.50", "udiv_32", "f0x4F7FFFFE", "f0x4F800000", 0, UNKNOWN),
    ("amdgpu6.00", "udiv_64", "= G_UMULH", "= G_MUL", 0, UNKNOWN),
)


# One flag on the first instruction with the opcode. A flag gives poison or the other zero, and the theorems for the lowerings have no
# flag. So none of these functions can be PROVED by them.
FLAGGED = {("amdgpu9.00", "u64_f32"): ("G_UITOFP", "G_FLDEXP"), ("amdgpu9.00", "s64_f16"): ("G_SITOFP", "G_FLDEXP", "G_FPTRUNC"),
           ("amdgpu9.00", "u64_f64"): ("G_UITOFP", "G_FLDEXP", "G_FADD"),
           ("amdgpu9.00", "f64_u64"): ("G_INTRINSIC_TRUNC", "G_FMUL", "G_FFLOOR", "G_FMA", "G_FPTOUI"),
           ("amdgpu9.00", "udiv_16"): ("G_UITOFP", "G_AMDGPU_RCP_IFLAG", "G_FMUL", "G_FPTOUI"),
           ("amdgpu9.00", "udiv_64"): ("G_UITOFP", "G_FADD", "G_FMUL", "G_INTRINSIC_TRUNC"),
           ("amdgpu11.00", "udiv_32"): ("G_UITOFP", "G_AMDGPU_RCP_IFLAG", "G_FMUL", "G_FPTOUI", "G_SELECT")}
# With x = 0, nsz permits -0.0. The value 2^63 - 1 is an infinity in f16, and ninf makes it poison.
WRONG = {("u64_f64", "G_FADD", "nsz"), ("s64_f16", "G_FPTRUNC", "nsz"), ("s64_f16", "G_FPTRUNC", "ninf")}


def flagged(name, op, flag):
    """The verdict of a function with a flag. The binding refuses some flags. A G_FLDEXP with a flag has no model: the preservation tier has it."""
    if op in ("G_AMDGPU_RCP_IFLAG", "G_FPTOUI", "G_SELECT") or (op in ("G_UITOFP", "G_SITOFP") and flag == "nsz"):
        return "UNSUPPORTED"
    return REFUTED if (name, op, flag) in WRONG else UNKNOWN


CHANGES += tuple((cpu, name, f"= {op} ", f"= {flag} {op} ", 0, flagged(name, op, flag))
                 for (cpu, name), ops in FLAGGED.items() for op in ops for flag in ("nsz", "nnan", "ninf"))


def run(*args, code):
    result = subprocess.run([gm, *args], capture_output=True, text=True)
    assert result.returncode in code, (args, result.returncode, result.stdout[:2000], result.stderr[:2000])
    return json.loads(result.stdout)


def split(text):
    """The module part and the functions of a MIR file."""
    module, *functions = text.split("--- |")[-1].split("\n---\n")
    return "--- |" + module, {part.split("\n")[0].removeprefix("name:").strip(): part for part in functions}


def header(module, count):
    """The module with one IR function for each changed function."""
    lines = [line for line in module.split("\n") if line.startswith("  target ")]
    functions = [f"  define void @case{k}() {{ unreachable }}" for k in range(count)]
    return "\n".join(["--- |", *lines, *functions, "..."])


def legalize(cpu, functions):
    """The rows of the legalizer for a CPU, and the two captured files."""
    source, evidence = Path(f"lowering-{cpu}.mir"), Path(f"lowering-{cpu}")
    source.write_text("".join(function(*case) for case in functions))
    report = run("pass", source, "--pass", "legalizer", "--run",
                 f"llc -mtriple={cpu}-mesa-mesa3d -O0 -run-pass=legalizer %s", "--forward", "--output", evidence, code=(0,))
    result, = report["runs"]
    return result["functions"], [(evidence / name).read_text() for name in ("old.mir", "new.mir")]


def main():
    wrong, files = {}, {}
    for cpu, (cases, open_rows) in CASES.items():
        functions = tuple(cases())
        rows, files[cpu] = legalize(cpu, functions)
        assert rows.keys() == {case[0] for case in functions}
        for name, row in rows.items():
            if row["status"] != (UNKNOWN if name in open_rows else PROVED):
                wrong[cpu, name] = row["status"], row.get("reason")
            elif name in open_rows:
                assert row["reason"] == NEEDS_DEVICE, (cpu, row)
            division = "div" in name or "rem" in name
            field = "deviceResult" if cpu in DEVICES and name.endswith(("_16", "_32")) else "approximate"
            assert row.get("approximate", row.get("deviceResult")) == ([RCP] if division else None), (cpu, row)
            assert not division or field in row and row["entryPolicy"] == "gmir-entry-v2", (cpu, row)
    assert not wrong, json.dumps({" ".join(key): value for key, value in wrong.items()}, indent=1)
    for cpu, (before, after) in files.items():
        changes = [change for change in CHANGES if change[0] == cpu]
        (module, old), (_, new) = split(before), split(after)
        sides = ["", ""]
        for number, (_, name, text, other, place, _) in enumerate(changes):
            assert text in new[name], (cpu, name, text)
            pieces = new[name].split(text)
            changed = text.join(pieces[:place + 1]) + other + text.join(pieces[place + 1:])
            for side, body in enumerate((old[name], changed)):
                sides[side] += "\n---\n" + body.replace(f"{name}\n", f"case{number}\n", 1)
        for side, name in enumerate(("before", "after")):
            Path(f"{name}-{cpu}.mir").write_text(header(module, len(changes)) + sides[side])
        report = run("diff", f"before-{cpu}.mir", f"after-{cpu}.mir", "--forward", "--output", f"changed-{cpu}", code=(0, 4))
        rows = report["runs"][0]["functions"]
        for number, change in enumerate(changes):
            row = rows[f"case{number}"]
            found = UNKNOWN if row["status"] == "TIMEOUT" else row["status"]
            if found != change[-1]:
                wrong[change] = row["status"], row.get("reason")
    assert not wrong, json.dumps({" ".join(map(str, key)): value for key, value in wrong.items()}, indent=1)


if sys.argv[1] == "prove":
    main()
else:
    for cpu in CASES:
        assert run("replay", "--strict", "--evidence", f"lowering-{cpu}", code=(0,))["status"] == "ACCEPTED"
