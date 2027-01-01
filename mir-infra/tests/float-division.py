"""Check the integer steps and the approximate reciprocal that the AMDGPU legalizer adds to a conversion or a division."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
evidence = Path("float-division-evidence")
PROVED, REFUTED, UNKNOWN = "PROVED", "REFUTED", "UNKNOWN"
RCP = "G_AMDGPU_RCP_IFLAG"
OPEN = f"no proof, and no counterexample because the result of an approximate operation is not known: {RCP}"
# The reason for a division of 25 to 32 bits. gfx1250 has no device model of the reciprocal.
NEEDS_DEVICE = OPEN.replace("no proof", f"no proof because a division of 25 to 32 bits needs the device model of {RCP}, which is not in use for this CPU")
X, XY = ["%x:_(i32) = COPY $vgpr0"], ["%x:_(i32) = COPY $vgpr0", "%y:_(i32) = COPY $vgpr1"]
WIDE = ["%x:_(i64) = COPY $vgpr0_vgpr1"]


def constant(name, value, ty="i32"):
    return f"%{name}:_({ty}) = G_CONSTANT {ty} {value}"


def single(name, bits):
    return f"%{name}:_(f32) = G_FCONSTANT float {bits}"


def normalized(convert="G_UITOFP", limit=32, sticky=True, scale=32):
    """LegalizerHelper.cpp, lowerU64ToF32WithSITOFP, and AMDGPULegalizerInfo.cpp, legalizeITOFP, for 64 bits to f32."""
    return ["%lo:_(i32), %hi:_(i32) = G_UNMERGE_VALUES %x(i64)", constant("k", limit), constant("one", 1), constant("e", scale),
            "%n:_(i32) = G_AMDGPU_FFBH_U32 %hi(i32)", "%s:_(i32) = G_UMIN %n, %k", "%w:_(i64) = G_SHL %x, %s(i32)",
            "%l:_(i32), %h:_(i32) = G_UNMERGE_VALUES %w(i64)", "%b:_(i32) = G_UMIN %one, %l",
            f"%o:_(i32) = {'G_OR %h, %b' if sticky else 'COPY %h(i32)'}", f"%f:_(f32) = {convert} %o(i32)",
            "%d:_(i32) = G_SUB %e, %s", "%r:_(f32) = G_FLDEXP %f, %d(i32)"]


def halves(scale=32):
    """The same function for 64 bits to f64."""
    return ["%lo:_(i32), %hi:_(i32) = G_UNMERGE_VALUES %x(i64)", constant("k", scale), "%a:_(f64) = G_UITOFP %hi(i32)",
            "%b:_(f64) = G_UITOFP %lo(i32)", "%c:_(f64) = G_FLDEXP %a, %k(i32)", "%r:_(f64) = G_FADD %c, %b"]


def conversions():
    single_, double = "%r:_(f32) = G_UITOFP %x(i64)", "%r:_(f64) = G_UITOFP %x(i64)"
    # Zero, the largest value, and the integers next to a tie or to the limit of the significand.
    for name, value in (("zero", 0), ("one", 1), ("largest", 2**64 - 1), ("exact", 2**24), ("tie_even", 2**24 + 1),
                        ("tie_odd", 2**24 + 3), ("high_tie", 2**63 + 2**39), ("high_sticky", 2**63 + 2**39 + 1),
                        ("high_below", 2**63 + 2**39 - 1), ("word", 2**32)):
        bits = value - 2**64 if value >= 2**63 else value
        entry = [constant("x", bits, "i64")]
        yield f"{name}_f32", [*entry, single_], [*entry, *normalized()], PROVED, "f32"
        yield f"{name}_f64", [*entry, double], [*entry, *halves()], PROVED, "f64"
    # The proof for each operand is a theorem of GMIR/WideConvert.lean.
    yield "wide_f32", [*WIDE, single_], [*WIDE, *normalized()], PROVED, "f32"
    yield "wide_f64", [*WIDE, double], [*WIDE, *halves()], PROVED, "f64"
    for name, options in (("signed", {"convert": "G_SITOFP"}), ("limit", {"limit": 31, "scale": 32}),
                          ("sticky", {"sticky": False}), ("scale", {"scale": 33})):
        yield f"wide_f32_{name}", [*WIDE, single_], [*WIDE, *normalized(**options)], REFUTED, "f32"
    yield "wide_f64_scale", [*WIDE, double], [*WIDE, *halves(31)], REFUTED, "f64"
    yield "wide_same", [*WIDE, *normalized()], [*WIDE, "%u:_(i64) = COPY %x(i64)", *normalized()], PROVED, "f32"


def added(low="G_UADDO", high="G_UADDE", carry="%c"):
    """LegalizerHelper.cpp, narrowScalarAddSub, with a conversion of the result."""
    return ["%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %x(i64)", constant("k", -2), constant("m", -1), constant("t", 1, "i1"),
            f"%l:_(i32), %c:_(i1) = {low} %a, %k", f"%h:_(i32), %d:_(i1) = {high} %b, %m, {carry}", "%r:_(f32) = G_UITOFP %h(i32)"]


def flagged(new, flags=("nsz", "nnan", "ninf")):
    """The function with one flag on one of its floating-point instructions."""
    for k, line in enumerate(new):
        result, _, rest = line.partition(" = ")
        op = rest.split(" ")[0]
        if op in ("G_FADD", "G_UITOFP", "G_FLDEXP"):
            for flag in flags:
                yield f"{op[2:].lower()}_{k}_{flag}", [*new[:k], f"{result} = {flag} {rest}", *new[k + 1:]]


def flags():
    """A flag gives poison or the other zero. The theorems for the lowerings have no flag, so they must not apply.
    The suite integer-lowering has the same for the other lowerings."""
    old = "%r:_(f64) = G_UITOFP %x(i64)"
    for name, new in flagged(halves()):
        op, _, flag = name.split("_")
        # For the input 0, nsz permits the result -0.0. The binding refuses nsz on a conversion.
        # A G_FLDEXP with a flag has no model, and the preservation tier has it.
        want = "UNSUPPORTED" if (op, flag) == ("uitofp", "nsz") else REFUTED if (op, flag) == ("fadd", "nsz") else UNKNOWN
        yield f"wide_f64_{name}", [*WIDE, old], [*WIDE, *new], want, "f64"


def reads():
    """A volatile load before the conversion. Its claim also compares the two loads."""
    load = ["%p:_(p1) = G_IMPLICIT_DEF", "%x:_(i64) = G_LOAD %p(p1) :: (volatile load (s64), addrspace 1)"]
    yield "read_f64", [*load, "%r:_(f64) = G_UITOFP %x(i64)"], [*load, *halves()], UNKNOWN, "f64"
    yield "read_f64_scale", [*load, "%r:_(f64) = G_UITOFP %x(i64)"], [*load, *halves(31)], UNKNOWN, "f64"


def carries():
    # The high word of x - 2, after the addition of the two words of -2.
    wide = ["%k:_(i64) = G_CONSTANT i64 -2", "%w:_(i64) = G_ADD %x, %k", "%l:_(i32), %h:_(i32) = G_UNMERGE_VALUES %w(i64)",
            "%r:_(f32) = G_UITOFP %h(i32)"]
    subtract = {"low": "G_USUBO", "high": "G_USUBE"}
    yield "carry_same", [*WIDE, *added()], [*WIDE, "%u:_(i64) = COPY %x(i64)", *added()], PROVED, "f32"
    yield "borrow_same", [*WIDE, *added(**subtract)], [*WIDE, "%u:_(i64) = COPY %x(i64)", *added(**subtract)], PROVED, "f32"
    for name, options in (("constant", {"carry": "%t"}), ("borrow", subtract)):
        yield f"carry_{name}", [*WIDE, *wide], [*WIDE, *added(**options)], REFUTED, "f32"
    # More than 128 operations. The last step of the chain is different in the second function.
    def chain(last):
        steps = [f"%l{k + 1}:_(i32), %c{k}:_(i1) = G_UADDO %l{k}, {last if k == 149 else '%hi'}" for k in range(150)]
        return ["%l0:_(i32), %hi:_(i32) = G_UNMERGE_VALUES %x(i64)", *steps, "%r:_(f32) = G_UITOFP %l150(i32)"]
    yield "long_same", [*WIDE, *chain("%hi")], [*WIDE, "%u:_(i64) = COPY %x(i64)", *chain("%hi")], PROVED, "f32"
    yield "long_other", [*WIDE, *chain("%hi")], [*WIDE, *chain("%l0")], REFUTED, "f32"
    yield "carry_wide", [*WIDE, *wide], [*WIDE, *added()], UNKNOWN, "f32"


def products():
    """SIInstructions.td, G_AMDGPU_MAD_64_32: the 65-bit sum of a 64-bit value and the product of two 32-bit values."""
    words = "%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %x(i64)"
    high, carry = ["%l:_(i32), %h:_(i32) = G_UNMERGE_VALUES %w(i64)", "%r:_(f32) = G_UITOFP %h(i32)"], ["%r:_(f32) = G_UITOFP %c(i1)"]
    exact = [words, "%za:_(i64) = G_ZEXT %a(i32)", "%zb:_(i64) = G_ZEXT %b(i32)", "%p:_(i64) = G_MUL %za, %zb",
             "%w:_(i64), %c:_(i1) = G_UADDO %p, %x"]

    def mad(first="%a", second="%b", third="%x"):
        return [words, f"%w:_(i64), %c:_(i1) = G_AMDGPU_MAD_U64_U32 {first}(i32), {second}, {third}"]
    yield "mad_high", [*WIDE, *exact, *high], [*WIDE, *mad(), *high], PROVED, "f32"
    yield "mad_carry", [*WIDE, *exact, *carry], [*WIDE, *mad(), *carry], PROVED, "f32"
    for name, options in (("square", {"second": "%a"}), ("other", {"first": "%b"})):
        yield f"mad_{name}", [*WIDE, *exact, *high], [*WIDE, *mad(**options), *high], REFUTED, "f32"
    zero = constant("o", 0, "i64")
    yield "mad_sum", [*WIDE, *exact, *high], [*WIDE, zero, *mad(third="%o"), *high], REFUTED, "f32"
    # The high bits of a G_ANYEXT have no value, and the high word and the carry of the sum read them. The low word does not: the
    # suite integer-lowering has the 64-bit divisions of LLVM with this operand.
    for name, part in (("high", ["%l:_(i32), %h:_(i32) = G_UNMERGE_VALUES %w(i64)", "%t:_(i32) = G_ADD %h, %h"]),
                       ("carry", ["%n:_(i32) = G_ZEXT %c(i1)", "%t:_(i32) = G_ADD %n, %n"])):
        use = [*part, "%r:_(f32) = G_UITOFP %t(i32)"]
        old = [words, "%x1:_(i64) = G_ZEXT %b(i32)", *exact[1:4], "%w:_(i64), %c:_(i1) = G_UADDO %p, %x1", *use]
        new = [words, "%x1:_(i64) = G_ANYEXT %b(i32)", *mad(third="%x1")[1:], *use]
        yield f"mad_open_{name}", [*WIDE, *old], [*WIDE, *new], REFUTED, "f32"
    yield "mad_carry_sum", [*WIDE, *exact, *carry], [*WIDE, zero, *mad(third="%o"), *carry], REFUTED, "f32"


def divided(convert="G_UITOFP", factor="f0x4F7FFFFE", rounds=2, step=1, rem=False):
    """AMDGPULegalizerInfo.cpp, legalizeUnsignedDIV_REM32Impl."""
    code = [f"%f:_(f32) = {convert} %y(i32)", f"%a:_(f32) = {RCP} %f(f32)", single("c", factor), "%m:_(f32) = G_FMUL %a, %c",
            "%z:_(i32) = G_FPTOUI %m(f32)", constant("zero", 0), "%ny:_(i32) = G_SUB %zero, %y", "%nz:_(i32) = G_MUL %ny, %z",
            "%u:_(i32) = G_UMULH %z, %nz", "%v:_(i32) = G_ADD %z, %u", "%q0:_(i32) = G_UMULH %x, %v", "%p:_(i32) = G_MUL %q0, %y",
            "%r0:_(i32) = G_SUB %x, %p", constant("one", step)]
    for k in range(rounds):
        code += [f"%t{k}:_(i1) = G_ICMP intpred(uge), %r{k}(i32), %y", f"%i{k}:_(i32) = G_ADD %q{k}, %one",
                 f"%q{k + 1}:_(i32) = G_SELECT %t{k}(i1), %i{k}, %q{k}", f"%j{k}:_(i32) = G_SUB %r{k}, %y",
                 f"%r{k + 1}:_(i32) = G_SELECT %t{k}(i1), %j{k}, %r{k}"]
    return [*code, f"%r:_(i32) = COPY %{'r' if rem else 'q'}{rounds}(i32)"]


def divisions():
    quotient = [*XY, "%r:_(i32) = G_UDIV %x, %y"]
    yield "quotient", quotient, [*XY, *divided()], UNKNOWN
    yield "remainder", [*XY, "%r:_(i32) = G_UREM %x, %y"], [*XY, *divided(rem=True)], UNKNOWN
    # The model has more results than the device, so a wrong lowering gets no counterexample.
    for name, options in (("signed", {"convert": "G_SITOFP"}), ("factor", {"factor": "f0x4F800000"}),
                          ("rounds", {"rounds": 1}), ("step", {"step": 2})):
        yield f"quotient_{name}", quotient, [*XY, *divided(**options)], UNKNOWN
    # The reciprocal is exact for 1 only.
    for name, value, ty, want in (("one", "f0x3F800000", "f32", PROVED), ("two", "f0x40000000", "f32", UNKNOWN),
                                  ("zero", "f0x00000000", "f32", UNKNOWN), ("minus_one", "f0xBF800000", "f32", UNKNOWN)):
        fold = {"two": "f0x3F000000", "zero": "f0x7F800000", "minus_one": "f0xBF800000"}.get(name, value)
        yield (f"reciprocal_{name}", [single("r", fold)],
               [single("x", value), constant("i", 1), "%g:_(f32) = G_UITOFP %i(i32)", f"%r:_(f32) = {RCP} %x(f32)"], want, ty)
    yield ("reciprocal_of_integer", [single("r", "f0x3F800000")],
           [constant("i", 1), "%g:_(f32) = G_UITOFP %i(i32)", f"%r:_(f32) = {RCP} %g(f32)"], PROVED, "f32")
    yield ("reciprocal_unused", [*X, "%r:_(f32) = G_UITOFP %x(i32)"],
           [*X, "%r:_(f32) = G_UITOFP %x(i32)", f"%a:_(f32) = {RCP} %r(f32)"], PROVED, "f32")


def kept():
    """The forms without a model. The preservation tier has them: an equal operation gets a proof, and a different one is open."""
    convert = [*X, "%f:_(f32) = G_UITOFP %x(i32)"]
    site = f"%r:_(f32) = {RCP} %f(f32)"
    yield "reciprocal_old", [*convert, site], [*convert, site, "%u:_(f32) = COPY %r(f32)"], PROVED
    yield "reciprocal_flag", [*convert, "%r:_(f32) = COPY %f(f32)"], [*convert, site.replace("= ", "= afn ")], UNKNOWN
    # LLVM permits another payload for a NaN, and the term of G_FLDEXP keeps it.
    scaled = [*convert, constant("k", 4), "%g:_(f32) = COPY $vgpr0", "%r:_(f32) = G_FLDEXP %g, %k(i32)"]
    yield "scaled_input", [*scaled], [*scaled, "%u:_(f32) = COPY %f(f32)"], PROVED
    yield "scaled_other", [*scaled], [*scaled[:-1], "%r:_(f32) = G_FLDEXP %g, %x(i32)"], UNKNOWN


def module(functions):
    text = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
    text += "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in functions)
    text += '  attributes #0 = { "target-cpu"="gfx1250" }\n...\n'
    for name, (lines, ty) in functions.items():
        out = "$vgpr0_vgpr1" if ty == "f64" else "$vgpr0"
        entry = [reg for reg in ("$vgpr0_vgpr1", "$vgpr1", "$vgpr0") if any(f"COPY {reg}" == s.split(" = ")[1] for s in lines)]
        live = f"    liveins: {', '.join(entry)}\n" if entry else ""
        body = [*lines, f"{out} = COPY %r({ty})", f"S_ENDPGM 0, implicit {out}"]
        text += f"---\nname: {name}\nbody: |\n  bb.0:\n{live}" + "".join(f"    {line}\n" for line in body) + "...\n"
    return text


def run(*args, code):
    result = subprocess.run([gm, *args], capture_output=True, text=True)
    assert result.returncode == code, (args, result.returncode, result.stdout[:2000], result.stderr[:2000])
    return json.loads(result.stdout)


def main():
    known = {name: (old, new, want, ty[0] if ty else "i32") for name, old, new, want, *ty in (*conversions(), *flags(), *reads(), *carries(), *products(), *divisions())}
    opaque = {name: (old, new, want, "f32") for name, old, new, want in kept()}
    for side, path in enumerate(("division-before.mir", "division-after.mir")):
        Path(path).write_text(module({name: (row[side], row[3]) for name, row in (known | opaque).items()}))
    report = run("diff", "division-before.mir", "division-after.mir", "--forward", "--strict-ci", "--output", evidence, code=4)
    rows = report["runs"][0]["functions"]
    assert rows.keys() == known.keys() | opaque.keys()
    wrong = {}
    for name, (old, new, want, _) in known.items():
        row = rows[name]
        # The speed of the computer decides between UNKNOWN and TIMEOUT.
        found = UNKNOWN if row["status"] == "TIMEOUT" else row["status"]
        if found != want or (want in (PROVED, REFUTED) and row["scope"] != "Function"):
            wrong[name] = row["status"], row.get("reason")
            continue
        site = any(RCP in line for line in new)
        assert row.get("approximate") == ([RCP] if site else None), (name, row)
        if site and row["status"] == UNKNOWN:
            assert row["reason"] == (NEEDS_DEVICE if any("G_UDIV" in line or "G_UREM" in line for line in old) else OPEN), (name, row)
        if want == PROVED:
            claim = (evidence / row["claim"]).read_text()
            assert (f'.call "{RCP}" 32 32 32 Reciprocal.run' in claim) == site, name
    for name, (*_, want, _) in opaque.items():
        row = rows[name]
        if row["status"] != want or not row.get("opaque") or "approximate" in row:
            wrong[name] = row["status"], row.get("reason")
    assert not wrong, json.dumps(wrong, indent=1)
    # With the two directions, the old side of one claim has the reciprocal. That claim has no answer.
    name = "reciprocal_one"
    for side, path in enumerate(("division-one.mir", "division-other.mir")):
        Path(path).write_text(module({name: (known[name][side], "f32")}))
    report = run("diff", "division-one.mir", "division-other.mir", "--output", f"{evidence}-both", code=0)
    row = report["runs"][0]["functions"][name]
    assert (row["status"], row["forwardStatus"]) == (UNKNOWN, PROVED), row
    assert row["reverse"]["reason"] == f"unconstrained result of {RCP} on the old side", row


if sys.argv[1] == "prove":
    main()
else:
    assert run("replay", "--strict", "--evidence", evidence, code=0)["status"] == "ACCEPTED"
