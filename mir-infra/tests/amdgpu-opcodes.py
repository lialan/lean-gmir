"""Check the integer and conversion opcodes of AMDGPU in functions: bit scans and byte conversions."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
evidence = Path("amdgpu-opcode-evidence")
X, WIDE = ["%x:_(i32) = COPY $vgpr0"], ["%x:_(i64) = COPY $vgpr0_vgpr1"]
HIGH, LOW, BYTE = "G_AMDGPU_FFBH_U32", "G_AMDGPU_FFBL_B32", "G_AMDGPU_CVT_F32_UBYTE"
PROVED, REFUTED = "PROVED", "REFUTED"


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
    yield "directions", [*X, f"%r:_(i32) = {HIGH} %x(i32)"], [*X, f"%r:_(i32) = {LOW} %x(i32)"], REFUTED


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


def gaps():
    """Forms that LLVM does not give a meaning, or that the binding does not read."""
    yield "scan_flag", f"%r:_(i32) = nsw {HIGH} %x(i32)", f"unsupported {HIGH}: instruction flags"
    yield "scan_narrow", f"%t:_(i16) = G_TRUNC %x(i32)\n%r:_(i32) = {LOW} %t(i16)", f"{LOW} requires an operand of 32 or 64 bits"
    yield "byte_flag", f"%r:_(i32) = nneg {BYTE}0 %x", f"unsupported {BYTE}0: instruction flags"


def module(functions):
    text = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
    text += "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in functions)
    text += '  attributes #0 = { "target-cpu"="gfx1250" }\n...\n'
    for name, (lines, ty) in functions.items():
        body = [*lines, f"$vgpr0 = COPY %r({ty})", "S_ENDPGM 0, implicit $vgpr0"]
        entry = "    liveins: $vgpr0_vgpr1\n" if WIDE[0] in body else "    liveins: $vgpr0\n"
        text += f"---\nname: {name}\nbody: |\n  bb.0:\n{entry}" + "".join(f"    {line}\n" for line in body) + "...\n"
    return text


def run(*args, code):
    result = subprocess.run([gm, *args], capture_output=True, text=True)
    assert result.returncode == code, (args, result.returncode, result.stdout[:2000], result.stderr[:2000])
    return json.loads(result.stdout)


def pairs():
    found = {}
    for name, old, new, want, *ty in (*scans(), *bytes_()):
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


if __name__ == "__main__" and sys.argv[1] == "prove":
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
        for opcode, meaning in ((HIGH, "AMDGPUGMIR.scan false"), (LOW, "AMDGPUGMIR.scan true"), (BYTE, "AMDGPUGMIR.ubyte ")):
            assert opcode not in code or meaning in claim, (name, meaning)
    assert {name: (rows[name]["status"], rows[name]["reason"]) for name in unsupported} == {
        name: ("UNSUPPORTED", reason) for name, reason in unsupported.items()}
elif __name__ == "__main__":
    assert run("replay", "--strict", "--evidence", evidence, code=0)["status"] == "ACCEPTED"
