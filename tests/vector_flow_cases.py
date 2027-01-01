"""MIR pairs for vectors across blocks: facts of single lanes and shared choices (acceptance case 27C17).

The format and the expectations are those of flag_cases.py. Each program has a branch, and most of them have a PHI of
a vector. A change is right only because of code in another block. The wrong variant of a pair changes that code, or it
needs the fact of one lane for another lane.

The choices have 2 bits, so that a refutation can examine every choice of the source.
"""
import re

import region_fixtures as fx
from flag_cases import OPEN, PROVED, REFUTED, VALID

V2, V4, C2 = "<2 x i32>", "<4 x i32>", "<2 x i2>"
INPUTS = {"x": ("i32", "$vgpr0"), "y": ("i32", "$vgpr1"), "i": ("i32", "$vgpr2"), "p": (V2, "$vgpr4_vgpr5"),
          "q": (V2, "$vgpr6_vgpr7"), "a": (V4, "$vgpr8_vgpr9_vgpr10_vgpr11"), "n": ("i32", "$vgpr12")}
RESULTS = {"i32": "$vgpr24", V2: "$vgpr32_vgpr33", V4: "$vgpr28_vgpr29_vgpr30_vgpr31", C2: None, "i2": None}


def op(name, text, ty=V2):
    return f"%{name}:_({ty}) = {text}\n"


def read(name):
    """The lines that read an input. A COPY has the width of the register, so %n comes from a G_TRUNC."""
    ty, register = INPUTS[name]
    if name == "n":
        return [f"%n_all:_({ty}) = COPY {register}", f"%n:_(i2) = G_TRUNC %n_all({ty})"]
    return [f"%{name}:_({ty}) = COPY {register}"]


def constant(name, values, w=32):
    """A vector of constants."""
    lanes = "".join(op(f"{name}_{k}", f"G_CONSTANT i{w} {x}", f"i{w}") for k, x in enumerate(values))
    return lanes + op(name, "G_BUILD_VECTOR " + ", ".join(f"%{name}_{k}(i{w})" for k in range(len(values))),
                      f"<{len(values)} x i{w}>")


def diamond(ty, define, one, two, merge, limit=4, *, split=False):
    """`%i < limit` goes to block 2. Block 1 has the code `one`. The result of the function is %r."""
    if split:
        poison = op("width", "G_CONSTANT i2 2", "i2") + op("poison", "G_SHL %n, %width(i2)", "i2")
        define = poison + define.replace("G_FREEZE %n", "G_FREEZE %poison")
    text = define + one + two + merge
    used = [n for n in INPUTS if n == "i" or any(f"%{n}{c}" in text for c in " ,()\n")]
    place = RESULTS[ty]
    seen = [f"{place} = COPY %r({ty})", f"S_ENDPGM 0, implicit {place}"] if place else [f"S_ENDPGM 0, implicit %r({ty})"]
    return fx.number([
        "bb.0:", "successors: %bb.1, %bb.2", "liveins: " + ", ".join(INPUTS[n][1] for n in used),
        *(s for n in used for s in read(n)), *define.strip().splitlines(),
        f"%c:_(i1) = G_ICMP intpred(ult), %i(i32), #{limit}", "G_BRCOND %c(i1), %bb.2", "G_BR %bb.1",
        "bb.1:", "successors: %bb.3", *one.strip().splitlines(), "G_BR %bb.3",
        "bb.2:", "successors: %bb.3", *two.strip().splitlines(), "G_BR %bb.3",
        "bb.3:", *merge.strip().splitlines(), *seen])


def phi(name, ty, one="s", two="t"):
    return op(name, f"G_PHI %{one}({ty}), %bb.1, %{two}({ty}), %bb.2", ty)


def facts(out):
    """The two lanes have different masks in block 0, so each lane has its own known bits in the later blocks."""
    masked = constant("k", (255, 65535)) + op("v", "G_AND %p, %k")
    other = op("s", "COPY %q(<2 x i32>)")
    keep = op("t", f"COPY %v({V2})")
    use = phi("r", V2)

    def arm(name, values, expected, define=masked):
        again = constant("m", values) + op("t", "G_AND %v, %m")
        out[name] = diamond(V2, define, other, again, use), diamond(V2, define, other, keep, use), expected
    arm("fact_arm", (255, 65535), PROVED)
    # Lane 1 has 16 bits. The 8 bits of lane 0 are no reason for it.
    arm("fact_other_lane", (255, 255), REFUTED)
    arm("fact_changed_definition", (255, 65535), REFUTED, masked.replace("i32 255", "i32 511"))
    arm("fact_exchanged_lanes", (255, 65535), REFUTED, constant("k", (65535, 255)) + op("v", "G_AND %p, %k"))

    # The PHI of a vector has a fact for a lane only if both arms give it.
    arms = constant("k", (15, 255)), constant("m", (63, 63))
    both = op("s", "G_AND %p, %k"), op("t", "G_AND %q, %m")
    final = phi("v", V2) + constant("e", (63, 255))
    for name, first, expected in (("fact_phi", both[0], PROVED), ("fact_phi_one_arm", op("s", "G_XOR %p, %k"), REFUTED)):
        out[name] = (diamond(V2, "".join(arms), first, both[1], final + op("r", "G_AND %v, %e")),
                     diamond(V2, "".join(arms), first, both[1], final + op("r", f"COPY %v({V2})")), expected)
    # The union of the lanes has 8 bits, but lane 0 has 6 bits and lane 1 has 8 bits.
    wrong = phi("v", V2) + constant("e", (63, 63))
    out["fact_phi_other_lane"] = (diamond(V2, "".join(arms), *both, wrong + op("r", "G_AND %v, %e")),
                                  diamond(V2, "".join(arms), *both, wrong + op("r", f"COPY %v({V2})")), REFUTED)


def indexes(out):
    """27C05: the branch bounds the index register. The change is in the arm that the bound protects."""
    # The other arm reads each lane, so both sides have the complete vector.
    other, use = op("s", f"G_VECREDUCE_XOR %a({V4})", "i32"), phi("r", "i32")
    written = op("v", "G_INSERT_VECTOR_ELT %a, %x(i32), %i(i32)", V4)
    back = written + op("t", f"G_EXTRACT_VECTOR_ELT %v({V4}), %i(i32)", "i32")
    plain = op("t", "COPY %x(i32)", "i32")
    for name, limit, there in (("index_bounded", 4, PROVED), ("index_smaller", 3, PROVED), ("index_too_large", 5, REFUTED)):
        out[name] = diamond("i32", "", other, plain, use, limit), diamond("i32", "", other, back, use, limit), there
        # Without a bound, the read can be poison, which every value refines.
        out[name + "_back"] = diamond("i32", "", other, back, use, limit), diamond("i32", "", other, plain, use, limit), PROVED


def choices(out):
    """One frozen value gives both lanes. The lanes go through the arms, the PHI and the code after it."""
    freeze, second = op("f", "G_FREEZE %n", "i2"), op("g", "G_FREEZE %n", "i2")
    build = "G_BUILD_VECTOR %{}(i2), %{}(i2)".format
    splat = "G_SPLAT_VECTOR %f(i2)"
    one = constant("k", (1, 1), 2)
    twice = op("s", "G_ADD %v, %v", C2), op("s", "G_SHL %v, %k(<2 x i2>)", C2)
    flip = op("t", "G_XOR %v, %k", C2), op("t", "G_ADD %v, %k", C2)
    use = phi("r", C2)
    source = freeze + one + op("v", splat, C2)
    target = freeze + one + op("v", build("f", "f"), C2)
    apart = freeze + second + one + op("v", build("f", "g"), C2)

    def pair(name, before, after, expected):
        out[name] = (diamond(C2, before, twice[0], flip[0], use, split=expected == REFUTED),
                     diamond(C2, after, twice[1], op("t", "G_XOR %k, %v", C2), use, split=expected == REFUTED),
                     expected)
    pair("choice_shared", source, target, PROVED)
    # Each lane alone has the same set of values as before. Only the pair of lanes is new.
    pair("choice_split", source, apart, REFUTED)
    pair("choice_joined", apart, target, PROVED)

    # The observation is after the PHI: the lanes are equal for one choice, so their difference is zero.
    def lanes(define, end, split=False):
        read = "".join(op(f"l{k}", f"G_EXTRACT_VECTOR_ELT %v({C2}), %h{k}(i32)", "i2") for k in (0, 1))
        points = "".join(op(f"h{k}", f"G_CONSTANT i32 {k}", "i32") for k in (0, 1))
        return diamond("i2", define + points, op("s", f"COPY %w({C2})", C2), op("t", "G_XOR %w, %k", C2), phi("v", C2) + read + end, split=split)
    joint, zero = op("r", "G_XOR %l0, %l1", "i2"), op("r", "G_CONSTANT i2 0", "i2")
    named = [x.replace("%v:", "%w:") for x in (source, target, apart)]
    out["choice_joint_kept"] = lanes(named[0], joint), lanes(named[1], op("r", "G_SUB %l0, %l1", "i2")), PROVED
    out["choice_joint_zero"] = lanes(named[0], joint), lanes(named[0], zero), PROVED
    out["choice_joint_split"] = lanes(named[0], joint, True), lanes(named[2], joint, True), REFUTED


def together(out):
    """One function has a frozen splat and a mask that only a fact of block 0 can remove."""
    freeze = "".join(op(x, "G_FREEZE %n", "i2") + op("w" + x, f"G_ZEXT %{x}(i2)", "i32") for x in "fg")
    shared, apart = (op("s", f"G_BUILD_VECTOR %wf(i32), %{x}(i32)") for x in ("wf", "wg"))
    masked = constant("k", (255, 65535)) + op("v", "G_AND %p, %k") + freeze
    keep, use = op("t", f"COPY %v({V2})"), phi("r", V2)

    def pair(name, one, mask, expected):
        out[name] = (diamond(V2, masked, shared, constant("m", mask) + op("t", "G_AND %v, %m"), use, split=one == apart),
                     diamond(V2, masked, one, keep, use, split=one == apart), expected)
    pair("both_fact_and_choice", shared, (255, 65535), PROVED)
    pair("both_split_choice", apart, (255, 65535), REFUTED)
    pair("both_other_lane", shared, (255, 255), REFUTED)


CONTROLS = ("supported", "supported_word", "volatile_word", "pointers", "supported_load", "float_lanes")


def outside():
    """27C19 pairs and their MachineVerifier errors, with None for each legal form.

    Each pair keeps the same vector instruction and replaces scalar multiplication by two with a shift.
    Only CONTROLS admit a function proof. The other forms are illegal or outside the model.
    """
    scalable, half, p1 = "<vscale x 4 x i32>", V2, "p1"
    # LLVM permits a COPY from a register to a scalable vector with this minimum size.
    given = {"a": (V4, "$vgpr0_vgpr1_vgpr2_vgpr3"), "b": (V4, "$vgpr4_vgpr5_vgpr6_vgpr7"), "h": (half, "$vgpr8_vgpr9"), "x": ("i32", "$vgpr10"),
             "s": (scalable, "$vgpr0_vgpr1_vgpr2_vgpr3"), "g": (p1, "$vgpr12_vgpr13"),
             "w": ("<2 x p1>", "$vgpr14_vgpr15_vgpr16_vgpr17"), "u": ("i32", "$vgpr20")}
    rows = dict(
        # Forms that LLVM rejects.
        short_mask=("G_SHUFFLE_VECTOR %a(<4 x i32>), %b, shufflemask(0, 1, 9, 3)", V4, "Out of bounds shuffle index"),
        lane_count=("G_ADD %a, %h", V4, "Type mismatch in generic instruction"),
        element_width=("G_ADD %a, %b", "<4 x i16>", "Type mismatch in generic instruction"),
        scalar_result=("G_ADD %a, %b", "i128", "Type mismatch in generic instruction"),
        predicate_shape=("G_ICMP intpred(eq), %a(<4 x i32>), %b", "<2 x i1>", "Generic vector icmp/fcmp must preserve number of lanes"),
        subvector_index=("G_EXTRACT_SUBVECTOR %a(<4 x i32>), 1", half,
                         "Index must be a multiple of the destination vector's minimum vector length"),
        step=("G_STEP_VECTOR i32 1", V4, "Destination type must be a scalable vector"),
        # Legal forms.
        scalable=("G_ADD %s, %s", scalable, None), scalable_splat=("G_SPLAT_VECTOR %x(i32)", scalable, None),
        wrong_flag=("exact G_ADD %a, %b", V4, None), flag_of_logic=("nuw G_AND %a, %b", V4, None), float_lanes=("G_FADD %a, %b", V4, None),
        compress=("G_VECTOR_COMPRESS %a, %m(<4 x i1>), %b", V4, None), pointers=("G_PTRTOINT %w(<2 x p1>)", "<2 x i64>", None),
        volatile=("G_LOAD %g(p1) :: (volatile load (<4 x s32>), addrspace 1)", V4, None),
        volatile_word=("G_LOAD %g(p1) :: (volatile load (s32), addrspace 1)", "i32", None))
    made = {"m": op("m", "G_TRUNC %b(<4 x i32>)", "<4 x i1>")}
    out = {}

    def both(code, to):
        before = "".join(text for n, text in made.items() if f"%{n}" in re.findall(r"%\w+", code))
        used = [n for n in given if n == "u" or f"%{n}" in re.findall(r"%\w+", before + code)]
        head = [f"%{n}:_({given[n][0]}) = COPY {given[n][1]}" for n in used] + before.splitlines() + [f"%r:_({to}) = {code}"]
        # The driver refuses an exit with a virtual and a physical result, so %r goes to a register if its type has one.
        place = {V4: "$vgpr24_vgpr25_vgpr26_vgpr27", "<2 x i64>": "$vgpr24_vgpr25_vgpr26_vgpr27", "i32": "$vgpr24"}.get(to)
        last = [f"{place} = COPY %r({to})"] * bool(place) + [f"S_ENDPGM 0, implicit $vgpr21, implicit {place or f'%r({to})'}"]
        return [fx.number([*head, *change, "$vgpr21 = COPY %t(i32)", *last])
                for change in (["%t = G_MUL %u, #2"], ["%k = G_CONSTANT i32 1", "%t = G_SHL %u, %k(i32)"])]
    for name, (code, to, error) in rows.items():
        out[name] = *both(code, to), error
    out["supported"] = *both("G_ADD %a, %b", V4), None
    out["supported_load"] = *both("G_LOAD %g(p1) :: (load (<4 x s32>), addrspace 1)", V4), None
    out["supported_word"] = *both("G_LOAD %g(p1) :: (load (s32), addrspace 1)", "i32"), None
    return out


def build():
    out = {}
    facts(out)
    together(out)
    indexes(out)
    choices(out)
    return out


__all__ = ["OPEN", "PROVED", "REFUTED", "VALID", "build", "outside"]
