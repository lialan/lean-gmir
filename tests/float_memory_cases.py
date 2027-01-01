"""MIR pairs for 29D05 to 29D08: floating-point values in memory.

The expected results come from LangRef.md and GenericOpcode.md at the model pin, before any run. Each case is
(old body, new body, expected). `BITS` has functions without a choice: `gmir diff` decides them, and strict replay accepts
the evidence. `CHOICES` has functions with a conversion or arithmetic. tests/RegionFloatMemory.lean has a theorem with the
name of each one, for each `FPEnv` and the memory contract of Phase 2.8. They also have a function verdict and strict replay.

`$vgpr0` or `$vgpr0_vgpr1` has the value, `$vgpr2_vgpr3` the address of the source and `$vgpr4_vgpr5` the address of the
result. All pointers are global (address space 1). The claim is about one execution context: no other agent changes or
sees the memory between two steps.
"""
from native_report import Limit

P = "%90:_(p1) = COPY $vgpr2_vgpr3"
Q = "%91:_(p1) = COPY $vgpr4_vgpr5"


def load(to, ty, memory, at="%90", op="G_LOAD", align=""):
    return f"{to}:_({ty}) = {op} {at}(p1) :: (load ({memory}){align}, addrspace 1)"


def store(value, ty, memory, at="%91", op="G_STORE", align=""):
    return f"{op} {value}({ty}), {at}(p1) :: (store ({memory}){align}, addrspace 1)"


def copied(ty, *code, value="%1", out=None):
    """Load a value of type `ty`, and store `value`."""
    return [P, Q, load("%1", ty, ty), *code, store(value, out or ty, out or ty)]


FORMS = {
    # Each mandatory form of the two fused accesses in tests/data/float-forms.json: (format of the register, format of the memory).
    "load": (("f32", "f16"), ("f64", "f32"), ("f64", "f16"), ("f32", "bf16"), ("f64", "bf16")),
    "store": (("f32", "f16"), ("f64", "f32"), ("f64", "f16"), ("f32", "bf16"), ("f64", "bf16"))}
PLACE = {"f32": "$vgpr0", "f64": "$vgpr0_vgpr1"}


def moved(offset, *code):
    """`code` with the address `%92` = source + `offset`."""
    return [P, f"%93:_(i64) = G_CONSTANT i64 {offset}", "%92:_(p1) = G_PTR_ADD %90, %93(i64)", *code]


def low(ty, at="%90", align=""):
    """The bits of a loaded 16-bit value, in `$vgpr0`."""
    return [P, load("%1", ty, ty, at, align=align), f"%2:_(i32) = G_ZEXT %1({ty})", "$vgpr0 = COPY %2(i32)"]


def both(stored, returned):
    """The value `%0` in `$vgpr0`. `stored` and `returned` are operations on it, or empty."""
    code, names = [], []
    for k, op in enumerate((stored, returned), 1):
        if op:
            code.append(f"%{k}:_(f32) = {op} %0")
        names.append(f"%{k}" if op else "%0")
    return [Q, "%0:_(f32) = COPY $vgpr0", *code, store(names[0], "f32", "f32"), f"$vgpr0 = COPY {names[1]}(f32)"]


NEGATED = [Q, "%0:_(i32) = COPY $vgpr0", "%1:_(i32) = G_CONSTANT i32 -2147483648", "%2:_(i32) = G_XOR %0, %1",
           store("%2", "i32", "s32"), "$vgpr0 = COPY %2(i32)"]
NEG_BITS = ["%2:_(i16) = G_CONSTANT i16 -32768", "%3:_(i16) = G_XOR %1, %2"]
BITS = {
    # 29D05: a copy keeps each bit. The format of the register has no effect on it.
    "copy_f16_as_i16": (copied("f16"), copied("i16"), True),
    "copy_i16_as_f16": (copied("i16"), copied("f16"), True),
    "copy_f32_as_i32": (copied("f32"), copied("i32"), True),
    "copy_v2f16_as_v2i16": (copied("<2 x f16>"), copied("<2 x i16>"), True),
    "copy_neg_f16": (copied("f16", "%2:_(f16) = G_FNEG %1", value="%2"), copied("i16", *NEG_BITS, value="%3"), True),
    # A quieted NaN and a zero without its sign are other bytes.
    "copy_quiets": (copied("f16"), copied("i16", "%2:_(i16) = G_CONSTANT i16 512", "%3:_(i16) = G_OR %1, %2", value="%3"), False),
    "copy_drops_sign": (copied("f16"), copied("f16", "%2:_(f16) = G_FABS %1", value="%2"), False),
    # The operand is a vector register, so the counterexample has a value for each lane.
    "store_neg_v2f16": ([Q, "%0:_(<2 x f16>) = COPY $vgpr0", store("%0", "<2 x f16>", "<2 x f16>")],
                        [Q, "%0:_(<2 x f16>) = COPY $vgpr0", "%1:_(<2 x f16>) = G_FNEG %0", store("%1", "<2 x f16>", "<2 x f16>")], False),
    # 29D06 and 29D07 without a conversion: the number of bytes. The new load reads two more bytes, which can be invalid.
    "wide_load": (low("f16"), [P, load("%1", "f32", "f32", align=", align 2"), "%2:_(i32) = G_BITCAST %1(f32)",
                               "%3:_(i32) = G_CONSTANT i32 65535", "%4:_(i32) = G_AND %2, %3", "$vgpr0 = COPY %4(i32)"], False),
    # The address can be a multiple of 2 only. The new load has undefined behavior there.
    "align_raised": (low("f16"), low("f16", align=", align 4"), False),
    "other_address": (low("f16"), moved(2, load("%1", "f16", "f16", "%92"), "%2:_(i32) = G_ZEXT %1(f16)", "$vgpr0 = COPY %2(i32)"),
                      False),
    # 29D08: the register is equal on both sides, and the memory is not. Then the other way.
    "joint_neg": ([Q, "%0:_(f32) = COPY $vgpr0", "%1:_(f32) = G_FNEG %0", store("%1", "f32", "f32"), "$vgpr0 = COPY %1(f32)"],
                  NEGATED, True),
    "joint_memory_sign": (both("G_FNEG", "G_FNEG"), both("", "G_FNEG"), False),
    "joint_register_sign": (both("G_FNEG", "G_FNEG"), both("G_FNEG", ""), False),
}


def extended(*code, result="%3", ty="f32"):
    return [P, *code, f"{PLACE[ty]} = COPY {result}({ty})"]


def split_load(memory="f16", at="%90", ty="f32"):
    """A load and an extension to `ty`."""
    return [load("%1", memory, memory, at), f"%3:_({ty}) = G_FPEXT %1({memory})"]


def fused_load(memory="f16", at="%90", ty="f32", align=""):
    return [load("%3", ty, memory, at, "G_FPEXTLOAD", align)]


def narrowed(*code, ty="f32", reg="$vgpr0"):
    """Store something of the value `%0`, and return the value."""
    return [Q, f"%0:_({ty}) = COPY {reg}", *code, f"{reg} = COPY %0({ty})"]


SPLIT_STORE = ["%1:_(f16) = G_FPTRUNC %0(f32)", store("%1", "f16", "f16")]
FUSED_STORE = [store("%0", "f32", "f16", op="G_FPTRUNCSTORE")]
D, DR = "f64", "$vgpr0_vgpr1"


def stored(ty, memory):
    """(the truncation of `ty` and a store, the fused store)"""
    return (narrowed(f"%1:_({memory}) = G_FPTRUNC %0({ty})", store("%1", memory, memory), ty=ty, reg=PLACE[ty]),
            narrowed(store("%0", ty, memory, op="G_FPTRUNCSTORE"), ty=ty, reg=PLACE[ty]))


def loaded(ty, memory):
    """(a load and the extension to `ty`, the fused load)"""
    return extended(*split_load(memory, ty=ty), ty=ty), extended(*fused_load(memory, ty=ty), ty=ty)


def equal():
    """29D06 and 29D07: the split form and the fused form of each access in `FORMS`, in both directions."""
    found = {}
    for kind, make in ("load", loaded), ("store", stored):
        for ty, memory in FORMS[kind]:
            split, fused = make(ty, memory)
            found[f"fuse_{kind}_{ty}_{memory}"] = split, fused, True
            found[f"split_{kind}_{ty}_{memory}"] = fused, split, True
    return found


def cut(shift, bias=0):
    """Store the upper bits of the f32 value `%0`, with another exponent bias. So the lost bits have no effect."""
    more = [f"%4:_(i32) = G_CONSTANT i32 {-bias}", "%5:_(i32) = G_ADD %3, %4"] if bias else []
    return narrowed("%1:_(i32) = G_BITCAST %0(f32)", f"%2:_(i32) = G_CONSTANT i32 {shift}", "%3:_(i32) = G_LSHR %1, %2(i32)", *more,
                    f"%6:_(i16) = G_TRUNC {'%5' if bias else '%3'}(i32)", store("%6", "i16", "s16"))


def observed(count, again=False):
    """29D08: store `fptrunc x` and return its bits. `count` 2 makes two conversions, and `again` reads the memory."""
    more = {(2, False): ["%2:_(f16) = G_FPTRUNC %0(f32)"], (1, True): [load("%2", "f16", "f16", "%91")]}.get((count, again), [])
    return [Q, "%0:_(f32) = COPY $vgpr0", "%1:_(f16) = G_FPTRUNC %0(f32)", store("%1", "f16", "f16"), *more,
            f"%3:_(i32) = G_ZEXT {'%2' if more else '%1'}(f16)", "$vgpr0 = COPY %3(i32)"]


def subtracted(stored, returned):
    """29D08: `fneg x` or `+0 - x` in memory and in the register. The two are different for x = +0."""
    rows = {"neg": "G_FNEG %0", "sub": "G_FSUB %5, %0"}
    names = {op: f"%{k}" for k, op in enumerate(rows, 1) if op in (stored, returned)}
    code = [f"{names[op]}:_(f32) = {rows[op]}" for op in names]
    zero = ["%5:_(f32) = G_FCONSTANT float 0.000000e+00"] if "sub" in names else []
    return [Q, "%0:_(f32) = COPY $vgpr0", *zero, *code, store(names[stored], "f32", "f32"), f"$vgpr0 = COPY {names[returned]}(f32)"]


CHOICES = {
    # 29D06: LegalizerHelper::narrowScalar and its opposite.
    **equal(),
    # The same bytes: a zero extension, another format, two more bytes, and another address.
    "load_zero_extends": (extended(*split_load()), [P, load("%1", "i32", "s16", op="G_ZEXTLOAD"), "$vgpr0 = COPY %1(i32)"], False),
    "load_other_format": (extended(*split_load()), extended(*fused_load("bf16")), False),
    "load_reads_more": (extended(*split_load()), extended(
        load("%1", "f32", "f32", align=", align 2"), "%2:_(i32) = G_BITCAST %1(f32)", "%4:_(f16) = G_TRUNC %2(i32)",
        "%3:_(f32) = G_FPEXT %4(f16)"), False),
    "load_other_address": (extended(*split_load()), [*moved(2, *fused_load(at="%92")), "$vgpr0 = COPY %3(f32)"], False),
    # The address can be a multiple of 2 only: a smaller alignment is no permission for a larger one.
    "load_raises_align": (extended(*split_load()), extended(*fused_load(align=", align 4")), False),
    # One fused load is one conversion. Two loads of the same bytes have two NaN choices.
    "load_twice": (extended(*fused_load(), "%4:_(i32) = G_BITCAST %3(f32)", "%5:_(i32) = G_XOR %4, %4", result="%3"), extended(
        *fused_load(), load("%6", "f32", "f16", op="G_FPEXTLOAD"), result="%6"), True),
    # 29D07. The returned register is the operand on each side.
    "store_raises_align": (narrowed(*SPLIT_STORE), narrowed(store("%0", "f32", "f16", op="G_FPTRUNCSTORE", align=", align 4")), False),
    # Truncation in the place of rounding. For f16 the exponent bias changes from 127 to 15: 112 << 10.
    "store_truncates_f16": (narrowed(*FUSED_STORE), cut(13, bias=112 << 10), False),
    "store_truncates_bf16": (stored("f32", "bf16")[1], cut(16), False),
    # Two roundings through f32 are not one rounding.
    "store_rounds_twice": (narrowed(store("%0", D, "f16", op="G_FPTRUNCSTORE"), ty=D, reg=DR),
                           narrowed("%1:_(f32) = G_FPTRUNC %0(f64)", store("%1", "f32", "f16", op="G_FPTRUNCSTORE"), ty=D, reg=DR),
                           False),
    "store_writes_more": (narrowed(*FUSED_STORE), narrowed(
        "%1:_(f16) = G_FPTRUNC %0(f32)", "%2:_(i32) = G_ZEXT %1(f16)", store("%2", "i32", "s32", align=", align 2")), False),
    # 29D08: one choice in the memory and in the register.
    "joint_forward": (observed(1, again=True), observed(1), True),
    "joint_two_choices": (observed(1), observed(2), False),
    "joint_one_choice": (observed(2), observed(1), True),
    "joint_zero": (subtracted("neg", "neg"), subtracted("neg", "sub"), False),
    "joint_zero_memory": (subtracted("neg", "neg"), subtracted("sub", "neg"), False),
}

# The two accesses inherit exactly the same environment. Exercise the f32 override and the base mode independently.
ENVIRONMENT = {f"{key}_{name}": (*pair, mode) for key, mode in (
    ("env", "float: preservesign"), ("base", "preservesign, float: ieee")) for name, pair in equal().items()}

# -2^-24 in f16 is 0x8001. Neither keeping the operand nor flushing it with preservesign permits +0.
# The wrong expansion overrides only this operand, testing the sign independently of a target's choice to flush.
ENVIRONMENT["env_load_wrong_sign"] = (
    loaded("f32", "f16")[1], extended(*split_load(), "%4:_(i16) = G_BITCAST %1(f16)", "%5:_(i16) = G_CONSTANT i16 -32767",
                                     "%6:_(i1) = G_ICMP intpred(eq), %4(i16), %5", "%7:_(f32) = G_FCONSTANT float 0.000000e+00",
                                     "%8:_(f32) = G_SELECT %6(i1), %7, %3", result="%8"), False, "preservesign, float: ieee")

# A two-step bf16 extension can match the direct operation under the widened reading. No unconditional R follows.
TWO_STEPS = loaded("f64", "bf16")[1], extended(
    load("%1", "bf16", "bf16"), "%2:_(f32) = G_FPEXT %1(bf16)", "%3:_(f64) = G_FPEXT %2(f32)", ty="f64")


# Correct, but without a proof: the memory rules of Phase 2.8 do not join two equal instructions of the old side.
OPEN = {"joint_neg_twice": (both("G_FNEG", "G_FNEG"), NEGATED)}

# Forms without a meaning, and a part of the reason.
GAPS = {
    "no_format": ([P, load("%1", "i32", "s16", op="G_FPEXTLOAD"), "$vgpr0 = COPY %1(i32)"], "fp-format-unknown"),
    "two_formats": ([P, Q, load("%1", "bf16", "f16"), store("%1", "bf16", "bf16")], "fp-operand|unmodeled"),
    "vector_extension": ([P, load("%1", "<2 x f32>", "<2 x f16>", op="G_FPEXTLOAD"), "$vgpr0_vgpr1 = COPY %1(<2 x f32>)"],
                         "fp-boundary|unmodeled"),
    "volatile": ([P, Q, load("%1", "f32", "f32"), store("%1", "f32", "f32").replace("(store", "(volatile store")],
                 "volatile-effect|fp-operand"),
    "atomic": ([P, Q, load("%1", "f32", "f32"), store("%1", "f32", "f32").replace("(store", "(store monotonic")],
               "atomic-effect|fp-operand"),
}
# MachineVerifier.cpp: the memory type must be narrower than the register.
INVALID = {
    "extension_not_narrower": [P, load("%1", "f32", "f32", op="G_FPEXTLOAD"), "$vgpr0 = COPY %1(f32)"],
    "truncation_not_narrower": [Q, "%0:_(f32) = COPY $vgpr0", store("%0", "f32", "f32", op="G_FPTRUNCSTORE")],
}


def limits():
    """Known limits (docs/supported.md, "Floating-point functions with blocks, loads or stores"): a conversion in a function with an access,
    and the two accesses with a conversion. Name of a pair: the limit with the verdict that the pair must have."""
    extend, truncate = "unsupported G_FPEXT", "unsupported G_FPTRUNC"
    fused_load, fused_store = (f"unsupported {op}: no model of this memory access" for op in ("G_FPEXTLOAD", "G_FPTRUNCSTORE"))
    reasons = {f"{form}_{kind}_{ty}_{memory}": reason
               for form, kind, reason in (("fuse", "load", extend), ("fuse", "store", truncate), ("split", "load", fused_load),
                                          ("split", "store", fused_store))
               for ty, memory in FORMS[kind]}
    reasons |= {f"{mode}_{n}": reason for mode in ("env", "base") for n, reason in reasons.items()}
    reasons |= {
        **dict.fromkeys(("load_raises_align", "load_reads_more", "load_zero_extends", "load_other_address", "load_other_format"), extend),
        **dict.fromkeys(("store_raises_align", "joint_two_choices", "joint_one_choice"), truncate),
        **dict.fromkeys(("store_truncates_f16", "store_truncates_bf16", "store_writes_more"), fused_store),
        "env_load_wrong_sign": fused_load,
        **dict.fromkeys(("load_twice", "store_rounds_twice"), "incomplete coverage"),
        "joint_forward": "unsupported mixed memory profile",
        "other_address": "unsupported G_PTR_ADD: computed address in a function without a store"}
    wanted = {n: "PROVED" if p[2] else "REFUTED" for n, p in {**BITS, **CHOICES, **ENVIRONMENT}.items()}
    return {**{n: Limit(wanted[n], "UNSUPPORTED", reason) for n, reason in reasons.items()},
            "joint_neg": Limit(wanted["joint_neg"], "UNKNOWN", "kernel did not discharge the complete claim")}


LIMITS = limits()
