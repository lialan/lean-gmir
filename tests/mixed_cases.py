"""MIR pairs with vector lanes and a floating-point conversion in one function (F27-058).

The conversion has a NaN result with several permitted bit patterns, so the function is an `FPProgram`, and the lanes are integer
instructions of the same program. The format is that of flag_cases.py.
"""
import region_fixtures as fx
from flag_cases import PROVED, REFUTED, VALID

HEAD = ["%x:_(i32) = COPY $vgpr0", "%y:_(i32) = COPY $vgpr1", "%w:_(i32) = COPY $vgpr2", "%s:_(i16) = G_TRUNC %w(i32)",
        "%h:_(f16) = G_BITCAST %s(i16)", "%z:_(i32) = G_CONSTANT i32 0", "%one:_(i32) = G_CONSTANT i32 1"]
WIDE = "%f:_(f32) = G_FPEXT %h(f16)"
END = ["$vgpr0 = COPY %r(i32)", "$vgpr1 = COPY %f(f32)", "S_ENDPGM 0, implicit $vgpr0, implicit $vgpr1"]
BUILD = "%v:_(<2 x i32>) = G_BUILD_VECTOR %x(i32), %y(i32)"
# Two regions, one for each lane, with the instructions of the two lanes interleaved on one side.
LANES = ["%a:_(i32) = G_ADD %x, %z", "%b:_(i32) = G_ADD %y, %z", "%c:_(i32) = G_XOR %a, %one", "%d:_(i32) = G_XOR %b, %one",
         "%v:_(<2 x i32>) = G_BUILD_VECTOR %c(i32), %d(i32)", "%r:_(i32) = G_XOR %c, %d"]
PLAIN = ["%c:_(i32) = G_XOR %x, %one", "%d:_(i32) = G_XOR %y, %one", "%v:_(<2 x i32>) = G_BUILD_VECTOR %c(i32), %d(i32)",
         "%r:_(i32) = G_XOR %c, %d"]


def read(k):
    return f"%r:_(i32) = G_EXTRACT_VECTOR_ELT %v(<2 x i32>), %{('z', 'one')[k]}(i32)"


def build():
    pairs = dict(
        fold=([BUILD, read(1), WIDE], ["%r:_(i32) = COPY %y(i32)", WIDE], PROVED),
        wrong_lane=([BUILD, read(1), WIDE], ["%r:_(i32) = COPY %x(i32)", WIDE], REFUTED),
        wrong_format=([BUILD, read(0), WIDE], [BUILD, read(0), "%q:_(f32) = G_FPEXT %h(f16)", "%f:_(f32) = G_FNEG %q"], REFUTED),
        interleaved=([*LANES[:3], WIDE, *LANES[3:]], [*PLAIN, WIDE], VALID))
    return {n: (*(fx.number([*HEAD, *side, *END]) for side in x[:2]), x[2]) for n, x in pairs.items()}
