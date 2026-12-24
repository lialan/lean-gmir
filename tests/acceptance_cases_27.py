"""MIR pairs for the final acceptance of Phase 2.7 (27D03, 27D05, 27D06).

`entries` has one proof and one refutation for each package: facts (A), scalars (B) and vectors (C).
`tampered` has, for each item of 27D05, a pair with a proof and a pair with one change and another meaning. The change is in the MIR
text only. The second pair is no proof, so evidence of the first pair must never carry it.
"""
from fact_cases import arm, constant
from flag_cases import PROVED, REFUTED
import vector_cases

NARROW = constant("k", "i32", 8) + "%c:_(i1) = G_ICMP intpred(ult), %x(i32), %k\n"
MASKED = constant("m", "i32", 7) + "%b:_(i32) = G_AND %x, %m\n"
SAME = "%b:_(i32) = COPY %x(i32)\n"


def body(code, ty="i32"):
    """One block with the inputs %a, %b (vectors), %x and %y, and one observation of %r. Other names are free here."""
    return vector_cases.body(code, ty, "abxy")


def guarded(edge):
    """The mask has no effect on the edge where %x is below 8. On the other edge it has one."""
    out = {}
    arm(out, "f", NARROW, MASKED, SAME, None, edge)
    return out["f"][:2]


def entries():
    """name -> (old, new, verdict)."""
    more = "%h:_(i32) = G_ASSERT_ZEXT %x, {}\n%r:_(i32) = G_XOR %h, %y"
    mask = "%k:_(i32) = G_CONSTANT i32 255\n%m:_(i32) = G_AND %x, %k\n%r:_(i32) = G_XOR %m, %y"
    fold = "%k:_(i32) = G_CONSTANT i32 {}\n%o:_(i32) = G_CONSTANT i32 8\n%r:_(i32) = G_UBFX %x, %o(i32), %k"
    byte = "%o:_(i32) = G_CONSTANT i32 8\n%k:_(i32) = G_CONSTANT i32 255\n%s:_(i32) = G_LSHR %x, %o(i32)\n%r:_(i32) = G_AND %s, %k"
    lanes = "%v:_(<4 x i32>) = G_SHUFFLE_VECTOR %a(<4 x i32>), %b, shufflemask({})\n%r:_(<4 x i32>) = G_ADD %v, %b"
    turned = "%v:_(<4 x i32>) = G_SHUFFLE_VECTOR %b(<4 x i32>), %a, shufflemask(4, 5, 2, 3)\n%r:_(<4 x i32>) = G_ADD %b, %v"
    return {
        "a_assertion": (body(more.format(8)), body(mask), PROVED),
        "a_assertion_wrong": (body(more.format(16)), body(mask), REFUTED),
        "a_branch": (*guarded(2), PROVED), "a_branch_wrong": (*guarded(1), REFUTED),
        "b_field": (body(fold.format(8)), body(byte), PROVED), "b_field_wrong": (body(fold.format(7)), body(byte), REFUTED),
        "c_lanes": (body(lanes.format("0, 1, 6, 7"), "<4 x i32>"), body(turned, "<4 x i32>"), PROVED),
        "c_lanes_wrong": (body(lanes.format("0, 1, 7, 6"), "<4 x i32>"), body(turned, "<4 x i32>"), REFUTED)}


def tampered():
    """item of 27D05 -> (the pair with a proof, the changed pair). Direction and conclusion change the request, so their pairs are equal.

    The total conclusion of `conclusion` has no verdict, because the old side can divide by zero."""
    product = "%k:_(i32) = G_CONSTANT i32 {}\n%r:_(i32) = G_MUL %x, %k"
    shifted = "%k:_(i32) = G_CONSTANT i32 {}\n%r:_(i32) = G_SHL %x, %k(i32)"
    one, other = "%r:_(i32) = G_ADD %x, %y", "%r:_(i32) = {}G_ADD %y, %x"
    low = "%t:_({0}) = G_TRUNC %x(i32)\n%r:_(i32) = G_ZEXT %t({0})"
    masked = "%k:_(i32) = G_CONSTANT i32 65535\n%r:_(i32) = G_AND %x, %k"
    lanes = "%c:_({0}) = G_BITCAST %a(<4 x i32>)\n%d:_({0}) = G_BITCAST %b(<4 x i32>)\n%s:_({0}) = G_{1} %c, %d\n%r:_(<4 x i32>) = G_BITCAST %s({0})"
    whole = "%r:_(<4 x i32>) = G_ADD %b, %a"
    picked = "%v:_(<4 x i32>) = G_SHUFFLE_VECTOR %a(<4 x i32>), %b, shufflemask({})\n%o:_(i32) = G_CONSTANT i32 0\n" \
             "%r:_(i32) = G_EXTRACT_VECTOR_ELT %v(<4 x i32>), %o(i32)"
    third = "%o:_(i32) = G_CONSTANT i32 3\n%r:_(i32) = G_EXTRACT_VECTOR_ELT %a(<4 x i32>), %o(i32)"
    compared = "%c:_(i1) = G_ICMP intpred({}), %{}(i32), %{}\n%r:_(i32) = G_ZEXT %c(i1)"
    kept = "%h:_(i32) = G_ASSERT_ZEXT %x, {}\n%r:_(i32) = G_XOR %h, %y"
    mask = "%k:_(i32) = G_CONSTANT i32 255\n%m:_(i32) = G_AND %x, %k\n%r:_(i32) = G_XOR %m, %y"
    chosen = "%k:_(i32) = G_CONSTANT i32 32\n%u:_(i32) = G_SHL %x, %k(i32)\n%f:_(i32) = G_FREEZE %u\n%g:_(i32) = G_FREEZE %u\n%z:_(i32) = G_SUB %f, {}\n%r:_(i32) = G_XOR %z, %x"
    nothing = "%z:_(i32) = G_CONSTANT i32 0\n%r:_(i32) = G_XOR %z, %x"
    divided, equal = "%r:_(i32) = G_UDIV %x, %y", "%z:_(i32) = G_CONSTANT i32 0\n%d:_(i32) = G_UDIV %x, %y\n%r:_(i32) = G_OR %d, %z"

    def observed(code, second):
        lines = body(code)
        return [*lines[:-1], f"$vgpr25 = COPY {second}(i32)", "S_ENDPGM 0, implicit $vgpr24, implicit $vgpr25"]

    def pair(old, new, ty="i32"):
        return body(old, ty), body(new, ty)
    drop = pair("%r:_(i32) = nuw G_ADD %x, %y", other.format(""))
    trap = pair(divided, equal)
    return {
        "source": (pair(product.format(8), shifted.format(3)), pair(product.format(4), shifted.format(3))),
        "target": (pair(product.format(8), shifted.format(3)), pair(product.format(8), shifted.format(4))),
        "direction": (drop, drop),
        "conclusion": (trap, trap),
        "flag": (pair(one, other.format("")), pair(one, other.format("nsw "))),
        "value_width": (pair(low.format("i16"), masked), pair(low.format("i8"), masked)),
        "vector_shape": (pair(lanes.format("<4 x i32>", "ADD").replace("G_BITCAST", "COPY"), whole, "<4 x i32>"),
                         pair(lanes.format("<8 x i16>", "ADD"), whole, "<4 x i32>")),
        "lane_map": (pair(picked.format("3, 2, 1, 0"), third), pair(picked.format("2, 3, 1, 0"), third)),
        "predicate": (pair(compared.format("ult", "x", "y"), compared.format("ugt", "y", "x")),
                      pair(compared.format("ult", "x", "y"), compared.format("uge", "y", "x"))),
        # The inputs %2 and %3 are %x and %y. The second result is equal on both sides, then another one.
        "output_set": ((observed(one, "%2"), observed(other.format(""), "%2")), (observed(one, "%2"), observed(other.format(""), "%3"))),
        "assumption": (pair(kept.format(8), mask), pair(kept.format(16), mask)),
        "path_edge": (guarded(2), guarded(1)),
        "choice_identity": (pair(nothing, chosen.format("%f")), pair(nothing, chosen.format("%g")))}
