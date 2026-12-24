"""MIR pairs for 29A01 to 29A08. The expected verdicts come from LangRef.md, before any run.

`CASES` maps a name to (IDs of docs/phase29/ledger.json, old body, new body, expected). `expected` is PROVED, REFUTED or the start
of the reason for "no verdict". `ENVIRONMENTS` has the same function in environments that are not the default one.
"""
import re

PROVED, REFUTED = "PROVED", "REFUTED"
KEYWORD = dict(f16="half", bf16="bfloat", f32="float", f64="double")
FRACTION = dict(f16=10, bf16=7, f32=23, f64=52)
WIDTH = dict(f16=16, bf16=16, f32=32, f64=64)


def boundary(ty):
    """The patterns of 29A01: zero, the least and the largest subnormal and normal number, infinity, a quiet and a signaling
    NaN, each one with both signs, and 1.0. `BOUNDARY` in test_region_float.py has the same patterns as numbers."""
    m, w = FRACTION[ty], WIDTH[ty]
    sign, top = 1 << w - 1, (1 << w - 1) - (1 << m)
    magnitudes = 0, 1, (1 << m) - 1, 1 << m, top - 1, top, top | 1 << m - 1, top | 1
    return [*(s | x for x in magnitudes for s in (0, sign)), ((1 << w - 2 - m) - 1) << m]


def number(value, w):
    return value - (1 << w) if value >> w - 1 else value


def live(*sides):
    """The sides of a pair with their live-in registers. LLVM rejects a function that reads a register without this line.
    A pass does not change the entry, so both sides declare each register that one of them reads."""
    texts = [s if isinstance(s, str) else "\n".join(s) for s in sides]
    reads = sorted(set(re.findall(r"= COPY (\$\w+)", "\n".join(texts))))
    if not reads:
        return sides
    head = "bb.0:\nliveins: " + ", ".join(reads) + "\n"
    texts = [head + t.removeprefix("bb.0:\n") for t in texts]
    return tuple(t if isinstance(s, str) else t.split("\n") for s, t in zip(sides, texts, strict=True))


def declared(text):
    """A module text in which each function also declares the live-ins of its entry block, as MIRPrinter does."""
    head, *parts = text.split("---\nname:")
    for k, part in enumerate(parts):
        registers = [r for line in re.findall(r"^ +liveins: (.*)$", part, re.M)[:1] for r in line.split(", ")]
        if registers:
            rows = "liveins:\n" + "".join(f"  - {{ reg: '{r}', virtual-reg: '' }}\n" for r in registers)
            parts[k] = part.replace("body:", rows + "body:", 1)
    return "---\nname:".join([head, *parts])


def constants(ty, values, spelling):
    """Each value of `values` in its own register. `spelling` writes one instruction list for a value and a register."""
    w, lines, copies = WIDTH[ty], [], []
    for k, v in enumerate(values):
        lines += spelling(ty, v, k)
        place = f"$vgpr{2 * k}_vgpr{2 * k + 1}" if w == 64 else f"$vgpr{k}"
        if w == 16:
            lines.append(f"%{3 * k + 2}:_(i32) = G_ZEXT %{3 * k + 1}(i16)")
        copies.append(f"{place} = COPY %{3 * k + (2 if w == 16 else 1)}(i{max(w, 32)})")
    # The fixture observes the registers that the last instructions copy.
    return lines + copies


def floating(ty, v, k):
    w = WIDTH[ty]
    return [f"%{3 * k}:_({ty}) = G_FCONSTANT {KEYWORD[ty]} f0x{v:0{w // 4}X}", f"%{3 * k + 1}:_(i{w}) = G_BITCAST %{3 * k}({ty})"]


def integral(ty, v, k):
    w = WIDTH[ty]
    return [f"%{3 * k + 1}:_(i{w}) = G_CONSTANT i{w} {number(v, w)}"]


def narrow(ty, *code, result):
    """A function of the low 16 bits of $vgpr0. AMDGPU passes a 16-bit value in this way. `result` is a register of type `ty`."""
    return ["%0:_(i32) = COPY $vgpr0", f"%1:_({ty}) = G_TRUNC %0(i32)", *code, f"%90:_(i32) = G_ZEXT {result}({ty})",
            "$vgpr0 = COPY %90(i32)"]


def whole(ty, *code, result, out=None):
    """A function of one register of type `ty`."""
    place = "$vgpr0_vgpr1" if ty == "f64" else "$vgpr0"
    return [f"%0:_({ty}) = COPY {place}", *code, f"$vgpr{'0_vgpr1' if (out or ty) == 'f64' else 0} = COPY {result}({out or ty})"]


def trip(ty):
    """Extend to f32, then truncate: the source of the historical fold."""
    return narrow(ty, f"%2:_(f32) = G_FPEXT %1({ty})", f"%3:_({ty}) = G_FPTRUNC %2(f32)", result="%3")


def keep(ty):
    return narrow(ty, result="%1")


def fixed_input(ty, bits, *code, result):
    """The operand %1 is one constant pattern."""
    return [f"%9:_(i16) = G_CONSTANT i16 {number(bits, 16)}", f"%1:_({ty}) = G_BITCAST %9(i16)", *code,
            f"%90:_(i32) = G_ZEXT {result}({ty})", "$vgpr0 = COPY %90(i32)"]


def observed(second, ty="f16"):
    """The bits of two reads of a conversion result. `second` makes an own conversion for the second read."""
    other = [f"%3:_(f32) = G_FPEXT %1({ty})"] if second else []
    return ["%0:_(i32) = COPY $vgpr0", f"%1:_({ty}) = G_TRUNC %0(i32)", f"%2:_(f32) = G_FPEXT %1({ty})", *other,
            "%4:_(i32) = G_BITCAST %2(f32)", f"%5:_(i32) = G_BITCAST {'%3' if second else '%2'}(f32)",
            "$vgpr0 = COPY %4(i32)", "$vgpr1 = COPY %5(i32)"]


def canonical(second, ty):
    """The bits of two reads of a result of G_FCANONICALIZE. `second` makes an own operation for the second read."""
    other = [f"%3:_({ty}) = G_FCANONICALIZE %1"] if second else []
    return ["%0:_(i32) = COPY $vgpr0", f"%1:_({ty}) = G_TRUNC %0(i32)", f"%2:_({ty}) = G_FCANONICALIZE %1", *other,
            f"%4:_(i32) = G_ZEXT %2({ty})", f"%5:_(i32) = G_ZEXT {'%3' if second else '%2'}({ty})",
            "$vgpr0 = COPY %4(i32)", "$vgpr1 = COPY %5(i32)"]


def difference(second):
    """The same with one observation: the XOR of both reads."""
    lines = observed(second)[:-2]
    return [*lines, "%6:_(i32) = G_XOR %4, %5", "$vgpr0 = COPY %6(i32)"]


def extended(ty, bits):
    return [f"%0:_({ty}) = G_FCONSTANT {KEYWORD[ty]} f0x{bits:04X}", f"%1:_(f32) = G_FPEXT %0({ty})", "$vgpr0 = COPY %1(f32)"]


def single(text):
    return [f"%0:_(f32) = G_FCONSTANT float {text}", "$vgpr0 = COPY %0(f32)"]


def zero(text):
    return [f"%0:_(f32) = G_FCONSTANT float {text}", "%1:_(i32) = G_BITCAST %0(f32)", "$vgpr0 = COPY %1(i32)"]


def masks(*lines):
    """Integer code that a pass also changes: `x & 255 & 15` to `x & 15`."""
    return [*lines, "$vgpr1 = COPY %82(i32)"]


MASKED = ["%80:_(i32) = COPY $vgpr1", "%83:_(i32) = G_CONSTANT i32 15"]
OLD_MASK = [*MASKED, "%84:_(i32) = G_CONSTANT i32 255", "%81:_(i32) = G_AND %80, %84", "%82:_(i32) = G_AND %81, %83"]
NEW_MASK = [*MASKED, "%82:_(i32) = G_AND %80, %83"]

BRANCH = """bb.0:
successors: %bb.1, %bb.2
%0:_(i32) = COPY $vgpr0
%1:_(f16) = G_TRUNC %0(i32)
%7:_(i32) = COPY $vgpr1
%8:_(i1) = G_TRUNC %7(i32)
G_BRCOND %8(i1), %bb.2
G_BR %bb.1
bb.1:
successors: %bb.2
{code}
G_BR %bb.2
bb.2:
%4:_(f16) = G_PHI %1(f16), %bb.0, {result}(f16), %bb.1
%5:_(i32) = G_ZEXT %4(f16)
$vgpr0 = COPY %5(i32)
S_ENDPGM 0, implicit $vgpr0"""
# 29A08: the function fptrunc_fpext_v2s16_to_v2s32_to_v2s16 of corpus5/prelegalizer-combiner-fptrunc_fpext.
HISTORY = (["%src:_(<2 x s16>) = COPY $vgpr0", "%fpext:_(<2 x s32>) = G_FPEXT %src(<2 x s16>)",
            "%fptrunc:_(<2 x s16>) = G_FPTRUNC %fpext(<2 x s32>)", "$vgpr0 = COPY %fptrunc(<2 x s16>)"],
           ["%src:_(<2 x s16>) = COPY $vgpr0", "$vgpr0 = COPY %src(<2 x s16>)"])


def build():
    c = {}
    for ty in WIDTH:
        old, new = (constants(ty, boundary(ty), f) for f in (floating, integral))
        c["import_" + ty] = (f"29A01.{ty}",), old, new, PROVED
        # The signaling NaN becomes the quiet NaN with its payload.
        signaling = (1 << WIDTH[ty] - 1) - (1 << FRACTION[ty]) | 1
        quiet = [v | 1 << FRACTION[ty] - 1 if v == signaling else v for v in boundary(ty)]
        c["import_quieted_" + ty] = (f"29A01.{ty}",), old, constants(ty, quiet, integral), REFUTED
    # 29A02
    c["one_f16"] = ("29A02.typed",), extended("f16", 0x3C00), single("1.000000e+00"), PROVED
    c["small_bf16"] = ("29A02.typed",), extended("bf16", 0x3C00), single("7.812500e-03"), PROVED
    c["one_as_bf16"] = ("29A02.typed",), extended("bf16", 0x3C00), single("1.000000e+00"), REFUTED
    c["trip_s16"] = ("29A02.untyped",), trip("s16"), keep("s16"), "fp-format-unknown"
    c["trip_i16"] = ("29A02.untyped",), trip("i16"), keep("i16"), "fp-format-unknown"
    c["neg_s16"] = ("29A02.untyped",), narrow("s16", "%2:_(s16) = G_FNEG %1", "%3:_(s16) = G_FNEG %2", result="%3"), keep(
        "s16"), "fp-format-unknown"
    # The keyword of a constant names a format, but the type of its register does not.
    for word in ("half", "bfloat"):
        for ty in ("s16", "i16"):
            tail = f"%1:_(i32) = G_ZEXT %0({ty})", "$vgpr0 = COPY %1(i32)"
            c[f"constant_{word}_{ty}"] = ("29A02.untyped",), [f"%0:_({ty}) = G_FCONSTANT {word} f0x3C00", *tail], [
                f"%0:_({ty}) = G_CONSTANT i16 15360", *tail], "fp-format-unknown"
    # 29A03
    c["bitcasts"] = ("29A03.bitcast",), narrow("f16", "%2:_(i16) = G_BITCAST %1(f16)", "%3:_(f16) = G_BITCAST %2(i16)",
                                               result="%3"), keep("f16"), PROVED
    c["zero_sign"] = ("29A03.zero",), zero("0.000000e+00"), zero("-0.000000e+00"), REFUTED
    # 29A05: "Unchanged NaN propagation" permits the operand, so the fold is a restriction. The other direction can
    # give the preferred NaN, and its source cannot.
    for ty, signaling, quiet in (("f16", 0x7C01, 0x7E01), ("bf16", 0x7F81, 0x7FC1)):
        c["trip_" + ty] = ("29A05.narrow",), trip(ty), keep(ty), PROVED
        c["reverse_" + ty] = ("29A05.widen",), keep(ty), trip(ty), REFUTED
        code = f"%2:_(f32) = G_FPEXT %1({ty})", f"%3:_({ty}) = G_FPTRUNC %2(f32)"
        for name, bits in (("signaling", signaling), ("quiet", quiet)):
            c[f"reverse_{name}_{ty}"] = ("29A05.widen",), fixed_input(ty, bits, result="%1"), fixed_input(
                ty, bits, *code, result="%3"), REFUTED
        # A value that is not a NaN has one result, so both directions hold for it.
        c["reverse_number_" + ty] = ("29A05.narrow",), fixed_input(ty, bits=0x3C01, *(), result="%1"), fixed_input(
            ty, 0x3C01, *code, result="%3"), None
    # 29A06: one execution has one NaN, and two conversions can have two.
    c["split"] = ("29A06.split",), observed(False), observed(True), REFUTED
    c["merge"] = ("29A06.merge",), observed(True), observed(False), PROVED
    c["split_xor"] = ("29A06.split",), difference(False), difference(True), REFUTED
    c["merge_xor"] = ("29A06.merge",), difference(True), difference(False), PROVED
    c["split_bf16"] = ("29A06.split",), observed(False, "bf16"), observed(True, "bf16"), REFUTED
    c["merge_bf16"] = ("29A06.merge",), observed(True, "bf16"), observed(False, "bf16"), PROVED
    # 29A07: a sign operation keeps a signaling NaN, and G_FCANONICALIZE does not.
    for ty in ("f16", "bf16"):
        c["double_neg_" + ty] = ("29A07.sign",), narrow(ty, f"%2:_({ty}) = G_FNEG %1", f"%3:_({ty}) = G_FNEG %2", result="%3"), keep(
            ty), PROVED
        c["drop_canonicalize_" + ty] = ("29A07.canonicalize",), narrow(
            ty, f"%2:_({ty}) = G_FCANONICALIZE %1", result="%2"), keep(ty), REFUTED
        c["add_canonicalize_" + ty] = ("29A07.canonicalize",), keep(ty), narrow(
            ty, f"%2:_({ty}) = G_FCANONICALIZE %1", result="%2"), REFUTED
        # One execution is a restriction of two. The answer for the opposite direction depends on the target: with one
        # canonical NaN both programs are equal, and with a free sign they are not. So there is no case for it.
        c["merge_canonicalize_" + ty] = ("29A07.canonicalize",), canonical(True, ty), canonical(False, ty), PROVED
    for ty in ("f32", "f64"):
        w = WIDTH[ty]
        for op, name, mask in (("G_FNEG", "XOR", 1 << w - 1), ("G_FABS", "AND", (1 << w - 1) - 1)):
            lowered = [f"%1:_(i{w}) = G_BITCAST %0({ty})", f"%2:_(i{w}) = G_CONSTANT i{w} {number(mask, w)}",
                       f"%3:_(i{w}) = G_{name} %1, %2", f"%4:_({ty}) = G_BITCAST %3(i{w})"]
            c[f"lower_{op[3:].lower()}_{ty}"] = ("29A07.sign",), whole(ty, f"%1:_({ty}) = {op} %0", result="%1"), whole(
                ty, *lowered, result="%4"), PROVED
        # A sign operation that also sets the quiet bit.
        quiet = [f"%1:_(i{w}) = G_BITCAST %0({ty})", f"%2:_(i{w}) = G_CONSTANT i{w} {number(1 << w - 1 | 1 << FRACTION[ty] - 1, w)}",
                 f"%3:_(i{w}) = G_XOR %1, %2", f"%4:_({ty}) = G_BITCAST %3(i{w})"]
        c["neg_and_quiet_" + ty] = ("29A07.sign",), whole(ty, f"%1:_({ty}) = G_FNEG %0", result="%1"), whole(
            ty, *quiet, result="%4"), REFUTED
        c["drop_canonicalize_" + ty] = ("29A07.canonicalize",), whole(
            ty, f"%1:_({ty}) = G_FCANONICALIZE %0", result="%1"), whole(ty, result="%0"), REFUTED
    c["drop_abs"] = ("29A07.sign",), narrow("f16", "%2:_(f16) = G_FABS %1", result="%2"), keep("f16"), REFUTED
    # 29A08
    c["history_s16"] = ("29A08.format",), *HISTORY, "fp-format-unknown"
    # Conversions in a larger function
    code = ["%2:_(f32) = G_FPEXT %1(f16)", "%3:_(f16) = G_FPTRUNC %2(f32)"]
    tail = "%90:_(i32) = G_ZEXT {}(f16)", "$vgpr0 = COPY %90(i32)"
    head = ["%0:_(i32) = COPY $vgpr0", "%1:_(f16) = G_TRUNC %0(i32)"]
    c["trip_and_masks"] = (), masks(*head, *OLD_MASK, *code, tail[0].format("%3"), tail[1]), masks(
        *head, *NEW_MASK, tail[0].format("%1"), tail[1]), PROVED
    c["trip_and_wrong_mask"] = (), masks(*head, *OLD_MASK, *code, tail[0].format("%3"), tail[1]), masks(
        *head, *[s.replace("i32 15", "i32 7") for s in NEW_MASK], tail[0].format("%1"), tail[1]), REFUTED
    stays = ["%9:_(i32) = G_CONSTANT i32 7", "$vgpr3 = COPY %9(i32)"]
    folded, kept = BRANCH.format(code="\n".join([*code, *stays]), result="%3"), BRANCH.format(code="\n".join(stays), result="%1")
    c["trip_in_branch"] = (), folded, kept, PROVED
    c["reverse_in_branch"] = (), kept, folded, REFUTED
    # The alignment of the base has no step for a branch that becomes empty. The same integer code has the same answer.
    c["trip_to_empty_branch"] = (), BRANCH.format(code="\n".join(code), result="%3"), BRANCH.format(
        code="", result="%1").replace("\n\n", "\n"), "contextBlocks[] phi edges"
    shared = [*code, "$vgpr1 = COPY %2(f32)"]
    # The new side reads the extension too. Then the source cannot quiet it and also give the operand back.
    c["trip_with_reader"] = (), [*narrow("f16", *code, result="%3"), shared[2]], [
        *narrow("f16", code[0], result="%1"), shared[2]], REFUTED
    c["context_only"] = (), masks(*head, *OLD_MASK, *shared, tail[0].format("%3"), tail[1]).copy(), masks(
        *head, *NEW_MASK, *shared, tail[0].format("%3"), tail[1]), PROVED
    # A 16-bit return value of an AMDGPU function: the high bits are arbitrary, so each side has two kinds of choices.
    arbitrary = [[s.replace("G_ZEXT", "G_ANYEXT") for s in lines] for lines in (trip("f16"), keep("f16"))]
    c["trip_anyext"], c["reverse_anyext"] = ((), *arbitrary, PROVED), ((), *arbitrary[::-1], REFUTED)
    unused = "%5:_(f32) = G_FPEXT %1(f16)"
    c["dead_removed"] = (), narrow("f16", unused, result="%1"), keep("f16"), PROVED
    c["dead_added"] = (), keep("f16"), narrow("f16", unused, result="%1"), PROVED
    c["other_format"] = (), observed(False), observed(False, "bf16"), REFUTED
    # A conversion of a NaN constant can select each permitted result.
    for name, bits, want in (("quieted", "7FC02000", PROVED), ("unchanged", "7F802000", PROVED), ("preferred", "FFC00000", PROVED),
                             ("infinity", "7F800000", REFUTED), ("other_payload", "7FC00001", None)):
        c["nan_constant_" + name] = (), extended("f16", 0x7C01), single("f0x" + bits), want
    # Forms without a meaning. tests/fastmath_cases.py has the flags with one.
    c["flag"] = (), narrow("f16", code[0].replace("G_", "nofpexcept G_"), code[1], result="%3"), keep("f16"), "fp-flags"
    c["neg_flag"] = (), narrow("f16", "%2:_(f16) = nofpexcept G_FNEG %1", "%3:_(f16) = G_FNEG %2", result="%3"), keep("f16"), "fp-flags"
    c["undef_operand"] = (), narrow("f16", "%2:_(f32) = G_FPEXT undef %7:_(f16)", code[1], result="%3"), keep(
        "f16"), "fp-undef-operand"
    c["vector_f16"] = (), *[[s.replace("s16", "f16").replace("s32", "f32") for s in part] for part in HISTORY], "unmodeled-type"
    c["fused"] = (), whole("f32", "%1:_(f32) = G_FMA %0, %0, %0", result="%1"), whole(
        "f32", "%1:_(f32) = G_FNEG %0", "%2:_(f32) = G_FNEG %1", "%3:_(f32) = G_FMA %2, %2, %2", result="%3"), PROVED
    c["remainder"] = (), whole("f32", "%1:_(f32) = G_FREM %0, %0", result="%1"), whole(
        "f32", "%1:_(f32) = G_FNEG %0", "%2:_(f32) = G_FNEG %1", "%3:_(f32) = G_FREM %2, %2", result="%3"), "unmodeled-opcode"
    return {name: (ids, *live(old, new), want) for name, (ids, old, new, want) in c.items()}


# The expected verdict None: LangRef does not decide it alone. Each reason is here, and `verdict` has the value.
OPEN = {
    # 0x3C01 is a number in both formats, so extend and truncate have one result: the value. But no rule of the search
    # adds a conversion to the new side, so the correct pair can stay without a verdict.
    "reverse_number_f16", "reverse_number_bf16",
    # A target can have the extra payload 1, and another one does not have it. No verdict holds for each target.
    "nan_constant_other_payload",
}

ENVIRONMENTS = {
    # The attribute of the function, and the start of the reason. None is the default environment.
    "ieee": ("denormal_fpenv(ieee|ieee)", None),
    "preservesign": ("denormal_fpenv(preservesign)", "fp-environment"),
    "f32_input": ("denormal_fpenv(ieee, float: ieee|preservesign)", "fp-environment"),
    # The usual form of a compute function that flushes `f32` subnormals.
    "f32_flush": ("denormal_fpenv(float: preservesign)", "fp-environment"),
    "dynamic": ("denormal_fpenv(dynamic)", "fp-environment"),
    "strictfp": ("strictfp", "fp-environment: strictfp"),
    "ieee_bit": ('"amdgpu-ieee"="false"', "fp-environment: amdgpu-ieee"),
}
