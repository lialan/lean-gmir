"""Check the exact intrinsics of AMDGPU that have steps in generic opcodes: fract, fmul.legacy, div.scale, div.fmas,
div.fixup, workitem.id and wavefrontsize."""
import json
from pathlib import Path
import re
import subprocess
import sys

gm = ".lake/build/bin/gmir"
evidence = Path("amdgpu-intrinsic-evidence")
PROVED, REFUTED = "PROVED", "REFUTED"
SINGLE = ["%x:_(f32) = COPY $vgpr0", "%y:_(f32) = COPY $vgpr1", "%z:_(f32) = COPY $vgpr2"]
DOUBLE = ["%x:_(f64) = COPY $vgpr0_vgpr1", "%y:_(f64) = COPY $vgpr2_vgpr3", "%z:_(f64) = COPY $vgpr4_vgpr5"]
SCALE = "G_INTRINSIC intrinsic(@llvm.amdgcn.div.scale)"


def intrinsic(name, *args, flags="", ty="f32", result="%r"):
    return f"{result}:_({ty}) = {flags}G_INTRINSIC intrinsic(@llvm.amdgcn.{name}), " + ", ".join(args)


def number(name, value, ty="f32"):
    return f"%{name}:_({ty}) = G_FCONSTANT {'float' if ty == 'f32' else 'double'} {value}"


def fract():
    for entry, ty, limit in ((SINGLE, "f32", "0x3FEFFFFFE0000000"), (DOUBLE, "f64", "0x3FEFFFFFFFFFFFFF")):
        x, real = entry[:1], intrinsic("fract", "%x", ty=ty)
        rest = [*x, f"%f:_({ty}) = G_FFLOOR %x", f"%d:_({ty}) = G_FSUB %x, %f"]
        steps = [*rest, number("k", limit, ty), f"%c:_(i1) = G_FCMP floatpred(ogt), %d, %k", f"%r:_({ty}) = G_SELECT %c, %k, %d"]
        yield f"fract_steps_{ty}", steps, [*x, real], PROVED, ty
        # The difference rounds to 1 for a small negative number.
        yield f"fract_limit_{ty}", [*x, real], [*rest[:-1], f"%r:_({ty}) = G_FSUB %x, %f"], REFUTED, ty
    yield "fract_sign", [SINGLE[0], intrinsic("fract", "%x")], [SINGLE[0], "%n:_(f32) = G_FNEG %x", intrinsic("fract", "%n")], REFUTED, "f32"


def legacy():
    entry, real = SINGLE[:2], intrinsic("fmul.legacy", "%x", "%y")
    zero = [*entry, number("o", "0.0"), "%a:_(i1) = G_FCMP floatpred(oeq), %x, %o", "%b:_(i1) = G_FCMP floatpred(oeq), %y, %o",
            "%c:_(i1) = G_OR %a, %b", "%m:_(f32) = G_FMUL %x, %y", "%r:_(f32) = G_SELECT %c, %o, %m"]
    yield "legacy_steps", zero, [*entry, real], PROVED, "f32"
    # The product of a zero and an infinity is a NaN, and that of 0 and -1 is -0.
    yield "legacy_product", [*entry, "%r:_(f32) = G_FMUL %x, %y"], [*entry, real], REFUTED, "f32"


def constant(name, value, ty):
    return f"%{name}:_({ty}) = G_CONSTANT {ty} {value}"


def flags():
    """A flag is a promise about the operands and the result. The new side can have the same flags, and it cannot add one."""
    for name, args in (("fract", ("%x",)), ("fmul.legacy", ("%x", "%y"))):
        entry, plain = SINGLE[:len(args)], intrinsic(name, *args)
        promised = intrinsic(name, *args, flags="nnan ninf nsz ")
        trip = ["%b:_(i32) = G_BITCAST %x", "%q:_(f32) = G_BITCAST %b", promised.replace("%x", "%q")]
        yield f"{name.replace('.', '_')}_flags_kept", [*entry, promised], [*entry, *trip], PROVED, "f32"
        yield f"{name.replace('.', '_')}_flags_added", [*entry, plain], [*entry, promised], REFUTED, "f32"


def scale(result, flag, numerator, ty):
    return f"%{result}:_({ty}), %{flag}:_(i1) = {SCALE}, %x({ty}), %y({ty}), {numerator}"


def fmas(condition, ty):
    return [f"%c:_(i1) = G_CONSTANT i1 {condition}", intrinsic("div.fmas", "%x", "%y", "%z", "%c", ty=ty)]


def fixup_steps(ty):
    """%x is the quotient, %y the denominator and %z the numerator. The mask 615 is the set of the NaNs, infinities and zeros."""
    bits, fraction, top, far = (32, 23, 255, 150) if ty == "f32" else (64, 52, 2047, 1075)
    w = f"i{bits}"

    def define(name, op, *args, kind=w):
        return f"%{name}:_({kind}) = {op} " + ", ".join(args)

    values = {"sign": -(1 << (bits - 1)), "most": (1 << (bits - 1)) - 1, "inf": top << fraction, "frac": fraction, "top": top,
              "far": -far, "none": 0}
    yield from (constant(name, value, w) for name, value in values.items())
    yield from (f"%{k}b:_({w}) = G_BITCAST %{k}({ty})" for k in "xyz")
    yield from (f"%{k}c:_(i1) = G_IS_FPCLASS %{k}({ty}), 615" for k in "yz")
    yield from (define("any", "G_OR", "%yc", "%zc", kind="i1"), define("no", "G_ICMP intpred(ult),", f"%xb({w})", "%none", kind="i1"),
                define("plain", "G_OR", "%any", "%no", kind="i1"), define("ratio", "G_FDIV", "%z", "%y", kind=ty))
    for k in "yz":
        yield from (define(f"{k}h", "G_LSHR", f"%{k}b", f"%frac({w})"), define(f"{k}e", "G_AND", f"%{k}h", "%top"))
    yield from (define("sx", "G_XOR", "%yb", "%zb"), define("s", "G_AND", "%sx", "%sign"), define("pm", "G_AND", "%xb", "%most"),
                define("m", "G_SMIN", "%pm", "%inf"), define("delta", "G_SUB", "%ze", "%ye"),
                define("tiny", "G_ICMP intpred(slt),", f"%delta({w})", "%far", kind="i1"),
                define("kept", "G_SELECT", "%tiny(i1)", "%none", "%m"), define("j", "G_OR", "%s", "%kept"),
                f"%f:_({ty}) = G_BITCAST %j({w})", define("r", "G_SELECT", "%plain(i1)", "%ratio", "%f", kind=ty))


def division():
    for entry, ty in ((SINGLE, "f32"), (DOUBLE, "f64")):
        two = entry[:2]
        # The immediate selects the operand that gets the factor.
        yield f"scale_operand_{ty}", [*two, scale("r", "c", 0, ty)], [*two, scale("r", "c", 1, ty)], REFUTED, ty
        # Both calls have the same condition.
        yield (f"scale_flag_{ty}", *([*two, scale("s", "c", k, ty), f"%r:_(i32) = G_ZEXT %c(i1)"] for k in (0, 1)), PROVED, "i32")
        yield f"fmas_plain_{ty}", [*entry, f"%r:_({ty}) = G_FMA %x, %y, %z"], [*entry, *fmas("false", ty)], PROVED, ty
        # The same call with a copy of an operand, for each condition.
        test, real = f"%t:_(i1) = G_FCMP floatpred(olt), %x({ty}), %y", intrinsic("div.fmas", "%x", "%y", "%z", "%t", ty=ty)
        bits = "i32" if ty == "f32" else "i64"
        trip = [f"%b:_({bits}) = G_BITCAST %x", f"%q:_({ty}) = G_BITCAST %b"]
        yield f"fmas_condition_{ty}", [*entry, test, real], [*entry, *trip, test, real.replace("%x", "%q")], PROVED, ty
        yield f"fixup_steps_{ty}", [*entry, *fixup_steps(ty)], [*entry, intrinsic("div.fixup", "%x", "%y", "%z", ty=ty)], PROVED, ty
        fixup = [*entry, intrinsic("div.fixup", "%x", "%y", "%z", ty=ty)]
        swapped = [*entry, intrinsic("div.fixup", "%x", "%z", "%y", ty=ty)]
        yield f"fixup_operands_{ty}", fixup, swapped, REFUTED, ty
    # A division by zero does not depend on the quotient, but a poison quotient gives poison.
    zero = [*SINGLE, number("o", "0.0")]
    poison = ["%b:_(i32) = G_BITCAST %x(f32)", "%k:_(i32) = G_CONSTANT i32 32", "%s:_(i32) = G_LSHR %b, %k(i32)",
              "%p:_(f32) = G_BITCAST %s(i32)"]
    yield "fixup_poison", [*zero, "%r:_(f32) = G_FDIV %z, %o"], [*zero, *poison, intrinsic("div.fixup", "%p", "%o", "%z")], REFUTED, "f32"


def packed(amount, mask=1023):
    return ["%w:_(i32) = COPY $vgpr31", f"%k:_(i32) = G_CONSTANT i32 {amount}", "%s:_(i32) = G_LSHR %w, %k",
            f"%m:_(i32) = G_CONSTANT i32 {mask}", "%r:_(i32) = G_AND %s, %m"]


def workitem():
    """The packed form has three fields of 10 bits in $vgpr31. The unpacked form has one register for each number."""
    for dim, amount in (("y", 10), ("z", 20)):
        real = [f"%r:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.{dim})"]
        yield f"workitem_{dim}_packed", real, packed(amount, 1023), PROVED, "i32"
        yield f"workitem_{dim}_back", packed(amount, 1023), real, PROVED, "i32"
        yield f"workitem_{dim}_field", real, packed(amount - 1, 1023), REFUTED, "i32"
    yield "workitem_y_narrow", ["%r:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.y)"], packed(10, 511), REFUTED, "i32"


def wave():
    """The attribute of the CPU gives waves of 32 lanes."""
    for size, want in ((32, PROVED), (64, REFUTED)):
        yield f"wave_{size}", ["%r:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.wavefrontsize)"], [constant("r", size, "i32")], want, "i32"


def launches():
    """The launch permits 256, 8 and 4 workitems in the three dimensions. The attribute has no meaning in the claim. So a
    wrong change is not PROVED, and it can be UNKNOWN."""
    for dim, reg, bound in (("x", "$vgpr0", 8), ("y", "$vgpr1", 3), ("z", "$vgpr2", 2)):
        real = [f"%r:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.{dim})"]
        for name, width in (("exact", bound), ("short", bound - 1)):
            yield (f"launch_{dim}_{name}", real, [f"%w:_(i32) = COPY {reg}", f"%r:_(i32) = G_ASSERT_ZEXT %w, {width}"],
                   "i32", name == "exact")
    # LLVM has no G_ASSERT_ZEXT for a packed field. A number above 7 is not a counterexample.
    for dim, amount in (("y", 10), ("z", 20)):
        real = [f"%r:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.{dim})"]
        yield f"packed_{dim}", packed(amount), real, "i32", True
        yield f"packed_{dim}_back", real, packed(amount), "i32", True
        yield f"packed_{dim}_wrong", real, packed(amount - 1), "i32", False


def impossible():
    """Without an attribute, the launch gives at most 1023 in each dimension, and 0 in the other bits of a packed register.
    A difference for another word is not a counterexample. It is also not a proof."""
    for dim, reg in (("y", "$vgpr1"), ("z", "$vgpr2")):
        real = [f"%r:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.{dim})"]
        plain = [f"%r:_(i32) = COPY {reg}"]
        yield f"free_{dim}", plain, real, "UNKNOWN", "i32"
        yield f"free_{dim}_back", real, plain, PROVED, "i32"
        yield f"free_{dim}_wrong", real, [constant("r", 5, "i32")], REFUTED, "i32"
    real = ["%r:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.z)"]
    top = ["%w:_(i32) = COPY $vgpr31", "%k:_(i32) = G_CONSTANT i32 20", "%r:_(i32) = G_LSHR %w, %k"]
    yield "workitem_top", top, real, "UNKNOWN", "i32"
    yield "workitem_top_back", real, top, "UNKNOWN", "i32"


def scaled():
    """The scaled sum of div.fmas is not G_FMA. The search for a counterexample does not have the scaled sum."""
    for entry, ty in ((SINGLE, "f32"), (DOUBLE, "f64")):
        yield f"fmas_scaled_{ty}", [*entry, f"%r:_({ty}) = G_FMA %x, %y, %z"], [*entry, *fmas("true", ty)], ty, False


def weak():
    return [*launches(), *scaled()]


def pairs():
    return {name: row for name, *row in (*fract(), *legacy(), *flags(), *division(), *workitem(), *wave(), *impossible())}


def gaps():
    """A flag without a meaning for the instruction, a type without an instruction, and a CPU without a model."""
    yield "flag_contract", "gfx1250", [*SINGLE, intrinsic("fract", "%x", flags="contract ")], "llvm.amdgcn.fract: instruction flags"
    yield "flag_division", "gfx1250", [*SINGLE, intrinsic("div.fixup", "%x", "%y", "%z", flags="nnan ")], "llvm.amdgcn.div.fixup: instruction flags"
    half = [*SINGLE, "%h:_(f16) = G_FPTRUNC %x(f32)"]
    yield ("half_legacy", "gfx1250", [*half, intrinsic("fmul.legacy", "%h", "%h", ty="f16", result="%m"), "%r:_(f32) = G_FPEXT %m(f16)"],
           "llvm.amdgcn.fmul.legacy: unsupported type f16")
    yield "old_fract", "gfx900", [*SINGLE, intrinsic("fract", "%x")], "llvm.amdgcn.fract: no model for the CPU gfx900"
    yield "old_fixup", "gfx90a", [*SINGLE, intrinsic("div.fixup", "%x", "%y", "%z")], "llvm.amdgcn.div.fixup: no model for the CPU gfx90a"


def module(functions):
    text = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
    cpus = sorted({cpu for _, cpu, _, _ in functions})
    for name, cpu, _, _ in functions:
        size = ' "amdgpu-flat-work-group-size"="8192,8192" !reqd_work_group_size !0' if name.startswith(("launch", "packed")) else ""
        text += f"  define void @{name}() #{cpus.index(cpu)}{size} {{ ret void }}\n"
    text += "".join(f'  attributes #{k} = {{ "target-cpu"="{cpu}" }}\n' for k, cpu in enumerate(cpus)) + "  !0 = !{i32 256, i32 8, i32 4}\n...\n"
    for name, _, lines, ty in functions:
        out = "$vgpr0_vgpr1" if ty == "f64" else "$vgpr0"
        live = ", ".join(re.findall(r" = COPY (\$\w+)", "\n".join(lines)))
        body = [*lines, f"{out} = COPY %r({ty})", f"SI_RETURN implicit {out}"]
        fields = [("$vgpr0", ""), ("$vgpr1", ""), ("$vgpr2", "")] if name.startswith(("launch", "free")) else [
            ("$vgpr31", f", mask: {1023 << k}") for k in (0, 10, 20)]
        mode = "machineFunctionInfo:\n  mode:\n    ieee: true\n    fp32-input-denormals: true\n    fp32-output-denormals: true\n"
        mode += "  argumentInfo:\n" + "".join(f"    workItemID{dim}: {{ reg: '{reg}'{mask} }}\n"
                                              for dim, (reg, mask) in zip("XYZ", fields))
        # Both sides of a pair have the same inputs.
        live = "$vgpr0, $vgpr1, $vgpr2" if name.startswith("free") else live
        live = f"    liveins: {live}\n" if live else ""
        text += f"---\nname: {name}\n{mode}body: |\n  bb.0:\n{live}" + "".join(f"    {line}\n" for line in body) + "...\n"
    return text


def run(*args, code):
    result = subprocess.run([gm, *args], capture_output=True, text=True)
    assert result.returncode == code, (args, result.returncode, result.stdout[:2000], result.stderr[:2000])
    return json.loads(result.stdout)


def files():
    known, unsupported = pairs(), list(gaps())
    for side, name in enumerate(("intrinsics-before.mir", "intrinsics-after.mir")):
        rows = [(key, "gfx1250", row[side], row[3]) for key, row in known.items()]
        rows += [(key, cpu, lines if side else [*SINGLE, number("r", "0.0")], "f32") for key, cpu, lines, _ in unsupported]
        rows += [(key, "gfx1250", row[side], row[2]) for key, *row in weak()]
        Path(name).write_text(module(rows))
    return known, unsupported


if __name__ == "__main__" and sys.argv[1] == "prove":
    known, unsupported = files()
    rows = run("diff", "intrinsics-before.mir", "intrinsics-after.mir", "--forward", "--strict-ci", "--output", evidence,
               code=4)["runs"][0]["functions"]
    wrong = {}
    for name, (_, _, want, _) in known.items():
        row = rows[name]
        if row["status"] != want or bool(row.get("witness")) != (want == REFUTED):
            wrong[name] = row["status"], row.get("reason")
    for name, _, _, reason in unsupported:
        if (rows[name]["status"], rows[name]["reason"]) != ("UNSUPPORTED", f"G_INTRINSIC: {reason}"):
            wrong[name] = rows[name]["status"], rows[name].get("reason")
    for name, _, _, _, proved in weak():
        if (rows[name]["status"] == PROVED) != proved or rows[name]["status"] == "UNSUPPORTED":
            wrong[name] = rows[name]["status"], rows[name].get("reason")
    assert not wrong, wrong
    assert rows.keys() == known.keys() | {name for name, *_ in (*unsupported, *weak())}
    # The scaled sum is the one operation of the library that no generic opcode has.
    claim = (evidence / rows["fmas_condition_f32"]["claim"]).read_text()
    assert ".divFmas" in claim
elif __name__ == "__main__":
    assert run("replay", "--strict", "--evidence", evidence, code=0)["status"] == "ACCEPTED"
