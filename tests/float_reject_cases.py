"""Pairs of functions whose floating-point meaning cannot be read from the MIR (29G02). No stage may give them a verdict,
except a refutation of the pairs in SIGN_ONLY.

Each pair is (old body, new body, old attributes, new attributes, what is missing). An attribute text is added to the IR
function of the snapshot, and `None` removes the IR module. The pairs stay without a verdict also when the operations have
a meaning, so the test asks for "no verdict and not unchanged" and not for the reason of one stage.
"""
X, Y = "%x:_(i32) = COPY $vgpr0", "%y:_(i32) = COPY $vgpr1"
OUT = "$vgpr0 = COPY %r(i32)"
FLUSH, DYNAMIC = "denormal_fpenv(preservesign)", "denormal_fpenv(dynamic)"


def wide(t):
    """Extend a value of 16 bits and return the bits of the f32 result."""
    return [X, f"%a:_({t}) = G_TRUNC %x(i32)", f"%f:_(f32) = G_FPEXT %a({t})", "%r:_(i32) = G_BITCAST %f(f32)", OUT]


def trip(t):
    return [X, f"%a:_({t}) = G_TRUNC %x(i32)", f"%f:_(f32) = G_FPEXT %a({t})", f"%b:_({t}) = G_FPTRUNC %f(f32)",
            f"%r:_(i32) = G_ANYEXT %b({t})", OUT]


def keep(t):
    return [X, f"%a:_({t}) = G_TRUNC %x(i32)", f"%r:_(i32) = G_ANYEXT %a({t})", OUT]


def add(op, *names, t="f32"):
    a, b = names or ("%a", "%b")
    return [X, Y, f"%a:_({t}) = G_BITCAST %x(i32)", f"%b:_({t}) = G_BITCAST %y(i32)", f"%s:_({t}) = {op} {a}, {b}",
            f"%r:_(i32) = G_BITCAST %s({t})", OUT]


def small(op):
    """An addition of 16 bits. The type of the operands gives no format."""
    return [X, Y, "%a:_(s16) = G_TRUNC %x(i32)", "%b:_(s16) = G_TRUNC %y(i32)", f"%s:_(s16) = {op}", "%r:_(i32) = G_ZEXT %s(s16)", OUT]


def memory(*load):
    return ["%p:_(p1) = COPY $vgpr0_vgpr1", *load, "%r:_(i32) = G_BITCAST %f(f32)", OUT]


def copysign(magnitude, sign, result="%m"):
    """G_FCOPYSIGN of a 32-bit magnitude and a 16-bit sign operand, or the opposite. `result` is its result or an operand."""
    read = {"f32": "G_BITCAST", "s16": "G_TRUNC"}
    return [X, Y, f"%xx:_({magnitude}) = {read[magnitude]} %x(i32)", f"%yy:_({sign}) = {read[sign]} %y(i32)",
            f"%m:_({magnitude}) = G_FCOPYSIGN %xx, %yy({sign})",
            f"%r:_(i32) = {'G_BITCAST' if magnitude == 'f32' else 'G_ZEXT'} {result}({magnitude})", OUT]


LANES = [X, "%v:_(<2 x s16>) = G_BITCAST %x(i32)"]
REJECT = {
    # The format is missing: s16 is equal to f16 and to bf16 for LLVM.
    "format_missing_extend": (wide("s16"), [X, "%r:_(i32) = COPY %x(i32)", OUT], "", "", "format"),
    "format_missing_add": (small("G_FADD %a, %b"), small("G_FADD %b, %a"), "", "", "format"),
    # 0x3c00 is 1 in f16 and 2^-7 in bf16 (29A02), so the extension of the constant has two answers.
    "format_missing_constant": (["%a:_(s16) = G_CONSTANT i16 15360", "%f:_(f32) = G_FPEXT %a(s16)", "%r:_(i32) = G_BITCAST %f(f32)", OUT],
                                ["%r:_(i32) = G_CONSTANT i32 1065353216", OUT], "", "", "format"),
    # G_FCOPYSIGN has two types, so each operand needs its own format. A result without the sign is wrong in each format.
    "format_missing_magnitude": (copysign("s16", "f32"), copysign("s16", "f32", "%xx"), "", "", "format"),
    "format_missing_sign": (copysign("f32", "s16"), copysign("f32", "s16", "%xx"), "", "", "format"),
    # The width is ambiguous: lanes of s16, as in the historical pair of 29A08.
    "width_ambiguous_lanes": ([*LANES, "%f:_(<2 x s32>) = G_FPEXT %v(<2 x s16>)", "%w:_(<2 x s16>) = G_FPTRUNC %f(<2 x s32>)",
                               "%r:_(i32) = G_BITCAST %w(<2 x s16>)", OUT], [X, OUT.replace("%r", "%x")], "", "", "format"),
    "width_ambiguous_trip": (trip("s16"), keep("s16"), "", "", "format"),
    # The memory type has no format. The extension of the same bytes from bf16 is another value.
    "format_missing_memory": (memory("%f:_(f32) = G_FPEXTLOAD %p(p1) :: (load (s16), addrspace 1)"),
                              memory("%h:_(f16) = G_LOAD %p(p1) :: (load (f16), addrspace 1)", "%f:_(f32) = G_FPEXT %h(f16)"), "", "", "format"),
    # The environment is missing, or the two sides have different ones.
    "attributes_missing": (trip("f16"), keep("f16"), None, None, "environment"),
    "attributes_differ": (add("G_FADD"), add("G_FMUL"), "", FLUSH, "environment"),
    "mode_dynamic": (add("G_FADD"), add("G_FMUL"), DYNAMIC, DYNAMIC, "environment"),
    "mode_strict": (add("G_FADD"), add("G_FMUL"), "strictfp", "strictfp", "environment"),
}
# These pairs change only the sign of the result. The sign is the highest bit in each format, so REFUTED is correct (fb8b5bfb).
SIGN_ONLY = "format_missing_magnitude", "format_missing_sign"
# A change of only one flag. The two sides are different programs, so the answer is never "unchanged". A later stage can
# prove or refute them. A pair drops the flag, and the test also adds it.
FLAGS = "nnan", "ninf", "nsz", "arcp", "contract", "afn", "reassoc"
FLAG_ONLY = {f"flag_{f}": (add(f"{f} G_FADD"), add("G_FADD")) for f in FLAGS}


def build():
    """The pairs that need no other attributes, as a case table: name to (old lines, new lines)."""
    pairs = {n: c[:2] for n, c in REJECT.items() if c[2] == c[3] == ""} | FLAG_ONLY
    return {n: [["bb.0:", *body, "S_ENDPGM 0, implicit $vgpr0"] for body in pair] for n, pair in pairs.items()}
