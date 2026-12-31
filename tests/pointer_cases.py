"""MIR pairs for addresses, conversions and masks (28A01, 28A02, 28A05 to 28A08).

Each entry is (source, target, expectation). The expectations were written before the first run.
OPEN means that the function must get no verdict because the model lacks a rule for the pair. UNKNOWN means that the model has the
pair and cannot decide it.
The outputs are address bits. No pair reads memory.
"""
import re

from flag_cases import OPEN, PROVED, REFUTED

# Address space -> (input register, integer type of an address and of an index).
PLACES = {0: ("$vgpr0_vgpr1", "i64"), 1: ("$vgpr0_vgpr1", "i64"), 3: ("$vgpr0", "i32"), 4: ("$vgpr0_vgpr1", "i64"),
          5: ("$vgpr0", "i32")}
# The register of an offset that is a second input.
OFFSET = {1: "$vgpr2_vgpr3", 5: "$vgpr1"}


def body(space, lines, result, ty=None):
    """The word %p is the input pointer, P its type and N the index type."""
    place, index = PLACES[space]
    words = {"%p": "%0", "N": index, "P": f"p{space}"}
    code = [f"%p:_(P) = COPY {place}", *lines, f"{place} = COPY {result}({ty or 'P'})", f"S_ENDPGM 0, implicit {place}"]
    return [re.sub(r"%p\b|\b[NP]\b", lambda m: words[m[0]], x) for x in code]


def const(reg, value):
    return f"{reg}:_(N) = G_CONSTANT N {value}"


def step(out, base, offset, flags=""):
    return f"{out}:_(P) = {flags}G_PTR_ADD {base}, {offset}(N)"


def build():
    out = {}

    def add(name, source, target, expected):
        out[name] = source, target, expected
    for space in (1, 5):
        two = body(space, [const("%1", 4), step("%2", "%p", "%1"), const("%3", 8), step("%4", "%2", "%3")], "%4")

        def one(k, flags=""):
            return body(space, [const("%1", k), step("%2", "%p", "%1", flags)], "%2")
        # 28A01: p + 4 + 8 against p + 12 and p + 11.
        add(f"chain_p{space}", two, one(12), PROVED)
        add(f"chain_p{space}_back", one(12), two, PROVED)
        add(f"chain_p{space}_wrong", two, one(11), REFUTED)
        # 28A02: zero and negative offsets. An address outside each object is formed without undefined behavior.
        same = body(space, [], "%p")
        add(f"zero_p{space}", one(0), same, PROVED)
        add(f"negative_p{space}", body(space, [const("%1", 4), step("%2", "%p", "%1"), const("%3", -4),
                                               step("%4", "%2", "%3")], "%4"), same, PROVED)
        largest = (1 << (63 if space == 1 else 31)) - 1
        around = body(space, [const("%1", largest), step("%2", "%p", "%1"), step("%3", "%2", "%1"), const("%4", 2),
                              step("%5", "%3", "%4")], "%5")
        add(f"wraps_p{space}", around, same, PROVED)
        # `nuw` gives poison if the address wraps, so the target can drop it and cannot add it.
        add(f"nuw_drop_p{space}", one(12, "nuw "), one(12), PROVED)
        add(f"nuw_add_p{space}", one(12), one(12, "nuw "), REFUTED)
        add(f"nuw_wraps_p{space}", around, body(space, [const("%1", -1), step("%2", "%p", "%1", "nuw ")], "%2"), REFUTED)
        # `nusw` gives poison if the unsigned address plus the signed offset is no address.
        moved = body(space, [f"%1:_(N) = G_PTRTOINT %p(P)", step("%2", "%p", "%1")], "%2")
        for name, k in (("", 12), ("_negative", -4)):
            add(f"nusw_drop{name}_p{space}", one(k, "nusw "), one(k), PROVED)
            add(f"nusw_add{name}_p{space}", one(k), one(k, "nusw "), REFUTED)
        # The offset 0 never gives poison. `nusw` with it is the model graph of the plain addition, so the target adds more.
        add(f"nusw_add_zero_p{space}", one(12), body(space, [const("%1", 0), step("%2", "%p", "%1", "nusw "), const("%3", 12),
                                                             step("%4", "%2", "%3")], "%4"), PROVED)
        # The offset is no constant. An address plus itself is an address for each sign: 2p, or 2p - 2^w for a large p.
        # The unsigned carry equals the sign bit of the offset, so the flag adds no condition.
        add(f"nusw_add_variable_p{space}", moved, [x.replace("G_PTR_ADD", "nusw G_PTR_ADD") for x in moved], PROVED)
        # The offset is a second input. Each sign occurs.
        plain, flagged = (body(space, [f"%1:_(N) = COPY {OFFSET[space]}", step("%2", "%p", "%1", flag)], "%2") for flag in ("", "nusw "))
        add(f"nusw_drop_input_p{space}", flagged, plain, PROVED)
        add(f"nusw_add_input_p{space}", plain, flagged, REFUTED)
        # For an offset that is not negative the two flags have one condition. The two instructions alone are one model
        # graph, so each side also has another offset. For -4 they never hold together.
        first, second = ([const("%1", 12), step("%2", "%p", "%1", flag)] for flag in ("nuw ", "nusw "))
        add(f"nusw_is_nuw_p{space}", body(space, [*first, const("%3", 4), step("%4", "%2", "%3"), step("%5", "%4", "%3")], "%5"),
            body(space, [*second, const("%3", 8), step("%4", "%2", "%3")], "%4"), PROVED)
        add(f"nusw_not_nuw_p{space}", one(-4, "nusw "), one(-4, "nuw "), REFUTED)
        add(f"nusw_nuw_poison_p{space}", one(-4, "nuw nusw "), one(7), PROVED)
        # `inbounds` is `nusw` and a condition on the object. The model has no objects, so the condition has no known value.
        # The target can drop it, or keep it for the same base and the same offset. It cannot get it.
        def both(first, second, flag="inbounds ", other="inbounds "):
            return body(space, [const("%1", first), step("%2", "%p", "%1", flag), const("%3", second), step("%4", "%2", "%3", other)],
                        "%4")
        for flag in ("inbounds ", "nuw inbounds "):
            name = flag.replace(" ", "_")
            add(f"{name}drop_p{space}", one(12, flag), one(12), PROVED)
            add(f"{name}add_p{space}", one(12), one(12, flag), "UNKNOWN")
        add(f"inbounds_is_nusw_p{space}", one(12, "inbounds "), one(12, "nusw "), PROVED)
        add(f"nusw_not_inbounds_p{space}", one(12, "nusw "), one(12, "inbounds "), "UNKNOWN")
        add(f"inbounds_keep_p{space}", both(4, 8), both(4, 8, other=""), PROVED)
        add(f"inbounds_other_base_p{space}", both(4, 8, other=""), both(8, 4, "", "inbounds "), "UNKNOWN")
        add(f"inbounds_other_offset_p{space}", one(12, "inbounds "), one(16, "inbounds "), "UNKNOWN")
        add(f"inbounds_drop_p{space}_wrong", one(12, "inbounds "), one(11), "UNKNOWN")
        # `nuw` on both sides, and only the target wraps for some addresses.
        add(f"nuw_other_offset_p{space}", both(4, 8, "nuw ", ""), one(12, "nuw "), REFUTED)
        # The mask keeps the address below the middle of the address space.
        low = [const("%1", largest), "%2:_(P) = G_PTRMASK %p, %1(N)", const("%3", 12)]
        add(f"nuw_add_masked_p{space}", *(body(space, [*low, step("%4", "%2", "%3", flag)], "%4") for flag in ("", "nuw ")), PROVED)
        # 28A08: a mask on a known multiple of 16, and on that address plus 4.
        clear = [const("%1", -16), "%2:_(P) = G_PTRMASK %p, %1(N)"]
        add(f"mask_twice_p{space}", body(space, [*clear, "%3:_(P) = G_PTRMASK %2, %1(N)"], "%3"), body(space, clear, "%2"), PROVED)
        moved = [*clear, const("%3", 4), step("%4", "%2", "%3")]
        add(f"mask_after_add_p{space}", body(space, [*moved, "%5:_(P) = G_PTRMASK %4, %1(N)"], "%5"),
            body(space, moved, "%4"), REFUTED)
        add(f"mask_unknown_p{space}", body(space, clear, "%2"), same, REFUTED)
    for space, (_, index) in PLACES.items():
        # 28A05: the round trip keeps the bits at equal width.
        same = body(space, [], "%p")
        trip = body(space, ["%1:_(N) = G_PTRTOINT %p(P)", "%2:_(P) = G_INTTOPTR %1(N)"], "%2")
        add(f"round_trip_p{space}", trip, same, PROVED)
        half = "i32" if index == "i64" else "i16"
        cut = body(space, ["%1:_(N) = G_PTRTOINT %p(P)", f"%2:_({half}) = G_TRUNC %1(N)", f"%3:_(N) = G_ZEXT %2({half})",
                           "%4:_(P) = G_INTTOPTR %3(N)"], "%4")
        add(f"round_trip_cut_p{space}", same, cut, REFUTED)
        # 28A05: a narrower integer is a truncation and a wider one is a zero extension (LangRef, ptrtoint).
        narrow = body(space, [f"%1:_({half}) = G_PTRTOINT %p(P)", f"%2:_(P) = G_INTTOPTR %1({half})"], "%2")
        add(f"narrow_cast_p{space}", same, narrow, REFUTED)
        add(f"narrow_cast_explicit_p{space}", cut, narrow, PROVED)
        double = "i128" if index == "i64" else "i64"
        add(f"wide_cast_p{space}", body(space, [f"%1:_({double}) = G_PTRTOINT %p(P)", f"%2:_(P) = G_INTTOPTR %1({double})"], "%2"),
            same, PROVED)
        # Each space has the same addition and the same mask.
        def moves(*offsets):
            lines, at = [], "%p"
            for k, x in enumerate(offsets):
                lines += [const(f"%{2 * k + 1}", x), step(f"%{2 * k + 2}", at, f"%{2 * k + 1}")]
                at = f"%{2 * k + 2}"
            return body(space, lines, at)
        add(f"sum_p{space}", moves(4, 8), moves(12), PROVED)
        add(f"sum_p{space}_wrong", moves(4, 8), moves(11), REFUTED)
        masks = [body(space, [const("%1", k), "%2:_(P) = G_PTRMASK %p, %1(N)"], "%2") for k in (-16, -32)]
        twice = body(space, [const("%1", -16), const("%2", -32), "%3:_(P) = G_PTRMASK %p, %1(N)", "%4:_(P) = G_PTRMASK %3, %2(N)"], "%4")
        add(f"masks_p{space}", twice, masks[1], PROVED)
        add(f"masks_p{space}_wrong", masks[0], masks[1], REFUTED)
        for flag in ("nuw", "nusw"):
            plain, flagged = (body(space, [const("%1", 12), step("%2", "%p", "%1", x)], "%2") for x in ("", flag + " "))
            add(f"each_{flag}_p{space}", flagged, plain, PROVED)
            add(f"each_{flag}_p{space}_wrong", plain, flagged, REFUTED)
    # 28A07: the casts between 0, 1 and 4 keep each bit, so null stays null. The private space reads state, and
    # object_cases.py has the local space.
    for a, b in ((0, 1), (1, 0), (0, 4), (4, 0), (1, 4), (4, 1)):
        there = body(a, [f"%1:_(p{b}) = G_ADDRSPACE_CAST %p(P)"], "%1", f"p{b}")
        add(f"cast_{a}_{b}_round", body(a, [f"%1:_(p{b}) = G_ADDRSPACE_CAST %p(P)", f"%2:_(P) = G_ADDRSPACE_CAST %1(p{b})"], "%2"),
            body(a, [], "%p"), PROVED)
        add(f"cast_{a}_{b}_wrong", there, body(a, [f"%1:_(p{b}) = G_ADDRSPACE_CAST %p(P)", "%2:_(i64) = G_CONSTANT i64 1",
                                                   f"%3:_(p{b}) = G_PTR_ADD %1, %2(i64)"], "%3", f"p{b}"), REFUTED)
    # Two views of one register in the two captures. The target reads the low half that the source computes, so an
    # entry state with two values for that half is not possible.
    half = ["$vgpr0 = COPY {}(i32)", "S_ENDPGM 0, implicit $vgpr0"]
    add("views_shared", ["%0:_(p1) = COPY $vgpr2_vgpr3", "%1:_(i64) = G_PTRTOINT %0(p1)", "%2:_(i32) = G_TRUNC %1(i64)",
                         half[0].format("%2"), half[1]], ["%0:_(i32) = COPY $vgpr2", half[0].format("%0"), half[1]], OPEN)
    # 28A06: a buffer pointer is non-integral, so a cast has no meaning although the widths are equal.
    trip = ["%0:_(i128) = G_CONSTANT i128 7", "%1:_(p8) = G_INTTOPTR %0(i128)", "%2:_(i128) = G_PTRTOINT %1(p8)",
            "%3:_(i32) = G_TRUNC %2(i128)", half[0].format("%3"), half[1]]
    seven = ["%0:_(i32) = G_CONSTANT i32 7", half[0].format("%0"), half[1]]
    add("buffer_round_trip", trip, seven, OPEN)
    add("buffer_round_trip_wrong", trip, [seven[0].replace("i32 7", "i32 8"), *seven[1:]], OPEN)
    add("buffer_dead_int_to_ptr", seven, ["%1:_(i128) = G_CONSTANT i128 7", "%2:_(p8) = G_INTTOPTR %1(i128)", *seven], OPEN)
    add("buffer_dead_ptr_to_int", seven, ["%1:_(p8) = COPY $sgpr0_sgpr1_sgpr2_sgpr3", "%2:_(i128) = G_PTRTOINT %1(p8)", *seven],
        OPEN)
    for a, b in ((5, 0),):
        add(f"cast_{a}_{b}_state", body(a, [f"%1:_(p{b}) = G_ADDRSPACE_CAST %p(P)", f"%2:_(P) = G_ADDRSPACE_CAST %1(p{b})"], "%2"),
            body(a, [], "%p"), OPEN)
    return out
