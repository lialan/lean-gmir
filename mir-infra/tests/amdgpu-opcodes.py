"""Check the integer and conversion opcodes of AMDGPU in functions: bit scans, byte conversions, and three operands."""
import json
from pathlib import Path
import re
import subprocess
import sys

gm = ".lake/build/bin/gmir"
evidence = Path("amdgpu-opcode-evidence")
X, WIDE = ["%x:_(i32) = COPY $vgpr0"], ["%x:_(i64) = COPY $vgpr0_vgpr1"]
HIGH, LOW, BYTE = "G_AMDGPU_FFBH_U32", "G_AMDGPU_FFBL_B32", "G_AMDGPU_CVT_F32_UBYTE"
SIGN = "G_INTRINSIC intrinsic(@llvm.amdgcn.sffbh)"
PROVED, REFUTED = "PROVED", "REFUTED"
FLOAT = "unsupported G_AMDGPU_FMIN3"
NARROW = "llvm.amdgcn.sffbh requires an operand and a result of 32 bits"
MEANING = {HIGH: "AMDGPUGMIR.scan false", LOW: "AMDGPUGMIR.scan true", SIGN: "AMDGPUGMIR.signScan ", BYTE: "AMDGPUGMIR.ubyte ",
           "G_AMDGPU_SMED3": "AMDGPUGMIR.median true", "G_AMDGPU_UMED3": "AMDGPUGMIR.median false",
           **{f"G_AMDGPU_{op}3": f"AMDGPUGMIR.{op.lower()}3" for op in ("SMIN", "SMAX", "UMIN", "UMAX")}}


def constant(name, value, ty="i32"):
    return f"%{name}:_({ty}) = G_CONSTANT {ty} {value}"


def scans():
    """LLVM gives "ctlz with -1 if input is zero" and "cttz with -1 if input is zero"."""
    for op, count, name in ((HIGH, "G_CTLZ", "high"), (LOW, "G_CTTZ", "low")):
        for entry, width in ((X, 32), (WIDE, 64)):
            scan = f"{op} %x(i{width})"
            capped = [*entry, f"%n:_(i32) = {scan}", constant("k", width), "%r:_(i32) = G_UMIN %n, %k"]
            raw = [*entry, f"%r:_(i32) = {scan}"]
            generic = [*entry, f"%r:_(i32) = {count} %x(i{width})"]
            undefined = [*entry, f"%r:_(i32) = {count}_ZERO_POISON %x(i{width})"]
            yield f"{name}_cap_{width}", generic, capped, PROVED
            # Only the input zero gives another result.
            yield f"{name}_raw_{width}", generic, raw, REFUTED
            yield f"{name}_zero_poison_{width}", undefined, raw, PROVED
            yield f"{name}_zero_poison_cap_{width}", undefined, capped, PROVED
            yield f"{name}_zero_poison_back_{width}", raw, undefined, REFUTED
        yield f"{name}_of_zero", [constant("r", -1)], [constant("x", 0), f"%r:_(i32) = {op} %x(i32)"], PROVED
    # A counterexample next to a division executes both programs.
    quotient = [*X, "%y:_(i32) = COPY $vgpr1", "%q:_(i32) = G_UDIV %x, %y"]
    yield "of_quotient", *([*quotient, f"%r:_(i32) = {op} %q(i32)"] for op in (HIGH, LOW)), REFUTED
    yield "directions", [*X, f"%r:_(i32) = {HIGH} %x(i32)"], [*X, f"%r:_(i32) = {LOW} %x(i32)"], REFUTED


def signs():
    """llvm.amdgcn.sffbh counts the equal bits at the top, and gives -1 if all bits are equal."""
    scan, cap, one = f"%n:_(i32) = {SIGN}, %x(i32)", constant("k", 32), constant("o", 1)
    legal = [*X, scan, cap, "%m:_(i32) = G_UMIN %n, %k", one, "%r:_(i32) = G_SUB %m, %o"]
    count = [*X, "%r:_(i32) = G_CTLS %x(i32)"]
    yield "sign_cap", count, legal, PROVED
    yield "sign_back", legal, count, PROVED
    # Only the inputs 0 and -1 give another result.
    yield "sign_raw", count, [*X, scan, one, "%r:_(i32) = G_SUB %n, %o"], REFUTED
    yield "sign_wrong_cap", count, [*X, scan, constant("k", 31), *legal[3:]], REFUTED
    yield "sign_lost", count, [*X, scan, cap, "%r:_(i32) = G_UMIN %n, %k"], REFUTED
    yield "sign_unsigned", [*X, f"%r:_(i32) = {SIGN}, %x(i32)"], [*X, f"%r:_(i32) = {HIGH} %x(i32)"], REFUTED
    for name, value in (("zero", 0), ("ones", -1)):
        yield f"sign_of_{name}", [constant("r", -1)], [constant("x", value), f"%r:_(i32) = {SIGN}, %x(i32)"], PROVED
    # The legalizer extends a narrow operand and subtracts the added sign bits.
    half = [*X, "%h:_(i16) = G_TRUNC %x(i32)"]
    wide = [*half, "%w:_(i32) = G_SEXT %h(i16)", scan.replace("%x", "%w"), *legal[2:5], "%c:_(i32) = G_SUB %m, %o"]
    for name, bits, want in (("sign_narrow", 16, PROVED), ("sign_narrow_lost", 15, REFUTED)):
        yield name, [*half, "%r:_(i32) = G_CTLS %h(i16)"], [*wide, constant("d", bits), "%r:_(i32) = G_SUB %c, %d"], want
    yield ("sign_poison", [*X, f"%r:_(i32) = {SIGN}, %x(i32)"],
           [*X, constant("k", 32), "%p:_(i32) = G_LSHR %x, %k(i32)", f"%r:_(i32) = {SIGN}, %p(i32)"], REFUTED)


def bytes_():
    """The selected byte of the register, converted to binary32. The conversion is exact."""
    half = [*X, "%h:_(i16) = G_TRUNC %x(i32)"]
    zero, free = ([*half, f"%z:_(i32) = {op} %h(i16)"] for op in ("G_ZEXT", "G_ANYEXT"))
    for ty in ("s32", "i32", "f32"):
        for k in range(4):
            shift = [*X, constant("k", 8 * k), "%s:_(i32) = G_LSHR %x, %k(i32)"]
            generic = [*shift, constant("m", 255), "%b:_(i32) = G_AND %s, %m", f"%r:_({ty}) = G_UITOFP %b(i32)"]
            target = [*X, f"%r:_({ty}) = {BYTE}{k} %x"]
            yield f"byte{k}_{ty}", generic, target, PROVED, ty
            if ty != "s32":
                continue
            yield f"byte{k}_next", generic, [*X, f"%r:_(s32) = {BYTE}{(k + 1) % 4} %x"], REFUTED, ty
            yield f"byte{k}_shifted", [*shift, f"%r:_(s32) = {BYTE}0 %s"], target, PROVED, ty
    low = [constant("m", 255), "%b:_(i32) = G_AND %x, %m"]
    yield "byte_masked", [*X, *low, "%r:_(s32) = G_UITOFP %b(i32)"], [*X, *low, f"%r:_(s32) = {BYTE}0 %b"], PROVED, "s32"
    yield ("byte_top", [*X, constant("k", 24), "%s:_(i32) = G_LSHR %x, %k(i32)", "%r:_(s32) = G_UITOFP %s(i32)"],
           [*X, f"%r:_(s32) = {BYTE}3 %x"], PROVED, "s32")
    yield ("byte_signed", [*X, "%h:_(i8) = G_TRUNC %x(i32)", "%s:_(i32) = G_SEXT %h(i8)", "%r:_(s32) = G_SITOFP %s(i32)"],
           [*X, f"%r:_(s32) = {BYTE}0 %x"], REFUTED, "s32")
    # The free bits of a G_ANYEXT reach only the bytes above the cut.
    for k, want in ((0, PROVED), (1, PROVED), (2, REFUTED), (3, REFUTED)):
        convert = f"%r:_(s32) = {BYTE}{k} %z"
        yield f"byte{k}_of_anyext", [*zero, convert], [*free, convert], want, "s32"
    # A poison operand gives poison.
    yield ("byte_poison", [*X, f"%r:_(s32) = {BYTE}0 %x"],
           [*X, constant("k", 32), "%p:_(i32) = G_LSHR %x, %k(i32)", f"%r:_(s32) = {BYTE}0 %p"], REFUTED, "s32")


def three():
    """The minimum, the maximum and the median of three integers, with one order for all operands."""
    for width in (16, 32):
        ty = f"i{width}"
        entry = [f"%{n}{'w' if width == 16 else ''}:_(i32) = COPY $vgpr{k}" for k, n in enumerate("xyz")]
        leave = []
        if width == 16:
            entry += [f"%{n}:_(i16) = G_TRUNC %{n}w(i32)" for n in "xyz"]
            leave = ["%o:_(i32) = G_SEXT %r(i16)"]
        out = "%o" if width == 16 else "%r"

        def side(*lines):
            return [*entry, *(line.replace(" = ", f":_({ty}) = ", 1) for line in lines), *leave, f"$vgpr0 = COPY {out}(i32)"]
        for op, other in (("SMIN", "SMAX"), ("SMAX", "UMAX"), ("UMIN", "SMIN"), ("UMAX", "UMIN")):
            name, target = f"{op.lower()}3_{width}", f"G_AMDGPU_{op}3"
            # The generic side has another order of the operands.
            yield name, side(f"%t = G_{op} %y, %z", f"%r = G_{op} %x, %t"), side(f"%r = {target} %x, %y, %z"), PROVED
            yield f"{name}_repeat", side(f"%r = G_{op} %x, %y"), side(f"%r = {target} %x, %y, %x"), PROVED
            yield f"{name}_lost", side(f"%t = G_{op} %x, %y", f"%r = G_{op} %t, %z"), side(f"%r = {target} %x, %y, %x"), REFUTED
            yield f"{name}_other", side(f"%r = {target} %x, %y, %z"), side(f"%r = G_AMDGPU_{other}3 %x, %y, %z"), REFUTED
        for sign, bounds in (("S", ("-7", "12")), ("U", ("7", "12"))):
            name, target = f"{sign.lower()}med3_{width}", f"G_AMDGPU_{sign}MED3"
            low, high = (f"%{n} = G_CONSTANT {ty} {v}" for n, v in zip(("l", "h"), bounds))
            clamp = side(low, high, f"%t = G_{sign}MAX %x, %l", f"%r = G_{sign}MIN %t, %h")
            yield name, clamp, side(low, high, f"%r = {target} %x, %l, %h"), PROVED
            yield f"{name}_order", side(f"%r = {target} %x, %y, %z"), side(f"%r = {target} %z, %x, %y"), PROVED
            yield (f"{name}_other", side(f"%r = {target} %x, %y, %z"),
                   side(f"%r = G_AMDGPU_{'U' if sign == 'S' else 'S'}MED3 %x, %y, %z"), REFUTED)


def gaps():
    """Forms that LLVM does not give a meaning, or that the binding does not read."""
    yield "scan_flag", f"%r:_(i32) = nsw {HIGH} %x(i32)", f"unsupported {HIGH}: instruction flags"
    yield "scan_narrow", f"%t:_(i16) = G_TRUNC %x(i32)\n%r:_(i32) = {LOW} %t(i16)", f"{LOW} requires an operand of 32 or 64 bits"
    yield "sign_wide", f"%w:_(i64) = G_ZEXT %x(i32)\n%n:_(i64) = {SIGN}, %w(i64)\n%r:_(i32) = G_TRUNC %n(i64)", NARROW
    yield "sign_half", f"%h:_(i16) = G_TRUNC %x(i32)\n%n:_(i16) = {SIGN}, %h(i16)\n%r:_(i32) = G_ANYEXT %n(i16)", NARROW
    yield "minimum_flag", "%r:_(i32) = nsw G_AMDGPU_SMIN3 %x, %x, %x", "unsupported G_AMDGPU_SMIN3: instruction flags"
    # LLVM does not state the result of the floating-point forms for a NaN.
    yield "float_minimum", "%f:_(f32) = G_BITCAST %x\n%g:_(f32) = G_AMDGPU_FMIN3 %f, %f, %f\n%r:_(i32) = G_BITCAST %g", FLOAT
    # An undefined offset can be outside the range of the field, also if nothing reads the field.
    yield ("field_undefined", "%u:_(i32) = G_IMPLICIT_DEF\n%k:_(i32) = G_CONSTANT i32 4\n%d:_(i32) = G_UBFX %x, %u(i32), %k\n"
           "%r:_(i32) = COPY %x", "dynamic bitfield range")
    yield "byte_flag", f"%r:_(i32) = nneg {BYTE}0 %x", f"unsupported {BYTE}0: instruction flags"
    # The symbol is no register operand. The report must still have a row for each other function of the file.
    yield ("symbol_operand", "%p:_(p1) = G_GLOBAL_VALUE @word\n%r:_(i32) = G_LOAD %p(p1) :: (load (i32) from @word, addrspace 1)",
           "unsupported G_GLOBAL_VALUE: an operand that has no model")


def module(functions):
    text = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n  @word = external addrspace(1) global i32\n'
    text += "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in functions)
    text += '  attributes #0 = { "target-cpu"="gfx1250" }\n...\n'
    for name, (lines, ty) in functions.items():
        body = [*lines, *([] if lines[-1].startswith("$vgpr0") else [f"$vgpr0 = COPY %r({ty})"]), "S_ENDPGM 0, implicit $vgpr0"]
        live = re.findall(r" = COPY (\$\w+)", "\n".join(body))
        entry = f"    liveins: {', '.join(live)}\n" if live else ""
        text += f"---\nname: {name}\nbody: |\n  bb.0:\n{entry}" + "".join(f"    {line}\n" for line in body) + "...\n"
    return text


def run(*args, code):
    result = subprocess.run([gm, *args], capture_output=True, text=True)
    assert result.returncode == code, (args, result.returncode, result.stdout[:2000], result.stderr[:2000])
    return json.loads(result.stdout)


def pairs():
    found = {}
    for name, old, new, want, *ty in (*scans(), *signs(), *bytes_(), *three()):
        found[name] = (old, new, want, ty[0] if ty else "i32")
    return found


def files():
    known = pairs()
    unsupported = {name: reason for name, _, reason in gaps()}
    for side, name in enumerate(("amdgpu-before.mir", "amdgpu-after.mir")):
        functions = {key: (row[side], row[3]) for key, row in known.items()}
        functions |= {key: ([*X, *body.splitlines()] if side else [*X, constant("r", 0)], "i32") for key, body, _ in gaps()}
        Path(name).write_text(module(functions))
    return known, unsupported


# The legalizer changes two regions, and the second one gets the scan. The proof is a sequence of both regions.
SEQUENCE = """define i32 @scan(i32 %x, i32 %y) {
  %low = trunc i32 %x to i8
  %a = zext i8 %low to i32
  %sum = add i32 %a, %y
  %count = call i32 @llvm.ctlz.i32(i32 %sum, i1 false)
  %result = add i32 %count, %y
  ret i32 %result
}
"""


def sequence():
    Path("amdgpu-scan.ll").write_text(SEQUENCE)
    report = run("pass", "amdgpu-scan.ll", "--pass", "legalizer", "--file-diff", "--run",
                 "llc -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250 -global-isel -global-isel-abort=1 %s",
                 "--strict-ci", "--output", f"{evidence}-sequence", code=0)
    row = report["runs"][0]["functions"]["scan"]
    assert (row["status"], row["proofPlan"], row["segments"]) == (PROVED, "region-sequence", 2), row
    [claim] = Path(f"{evidence}-sequence").rglob("claim-0.lean")
    assert MEANING[HIGH] in claim.read_text()


if __name__ == "__main__" and sys.argv[1] == "prove":
    sequence()
    known, unsupported = files()
    rows = run("diff", "amdgpu-before.mir", "amdgpu-after.mir", "--forward", "--strict-ci", "--output", evidence,
               code=4)["runs"][0]["functions"]
    assert rows.keys() == known.keys() | unsupported.keys()
    for name, (_, new, want, _) in known.items():
        row = rows[name]
        assert (row["status"], row["scope"], row["direction"]) == (want, "Function", "new_refines_old"), (name, row)
        assert bool(row.get("witness")) == (want == REFUTED), (name, row)
        # The certificate states that the code of the target opcode has the meaning of the library.
        claim = (evidence / row["claim"]).read_text()
        code = "\n".join(new)
        for opcode, meaning in MEANING.items():
            assert opcode not in code or meaning in claim, (name, meaning)
    assert {name: (rows[name]["status"], rows[name]["reason"]) for name in unsupported} == {
        name: ("UNSUPPORTED", reason) for name, reason in unsupported.items()}
elif __name__ == "__main__":
    for path in (evidence, f"{evidence}-sequence"):
        assert run("replay", "--strict", "--evidence", path, code=0)["status"] == "ACCEPTED"
