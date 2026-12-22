"""Fast-math flags and `nneg` on floating-point operations (Phase 2.9, C2).

Source: LangRef.md at the model pin, "Fast-Math Flags" and "Rewrite-based flags", and the text of each
operation. There are two kinds of flags, and this module keeps them apart.

A VALUE flag changes the result of its own instruction. `expanded` writes it as instructions that the model
already has, so no flag needs a new rule in a proof:

    nnan, ninf   poison if an operand or the result is a NaN, or an infinity. For G_SELECT only the result counts.
    nneg         on G_UITOFP: poison if the operand is negative
    nsz          each operand that is a zero can have the other sign. This is a choice of the one execution.
                 For G_SITOFP and G_UITOFP it is the sign of a zero result.

The poison is `nuw G_ADD bad, bad` on `i1`, which is poison exactly if `bad` is 1, and a G_SELECT with it as the
condition. GMIR/FPFlags.lean proves the meaning (`guard_eval`).

A REWRITE flag (contract, reassoc, arcp, afn) changes no result. It permits another expression, and only if EACH
instruction of the expression has the flag. `expanded` returns these flags as the licence of the function.
The mark `checked` in a licence is not a permission. It says that the instruction also has nnan, ninf or nneg, so
instructions around it test its result. A rewrite must keep these tests on the ORIGINAL result, because the new
expression can give a NaN or an infinity where the original one gives a number.
GMIR/FPLicence.lean has the claim for them. A function with a licence gets no verdict from the production path.

G_FCMP: LangRef.md says that only `nnan`, `ninf` and `reassoc` have an effect. The first two are above. The effect
of `reassoc` has no text, so it is a gap. The other flags have no effect there.

Each other form is a gap, with the reason `fp-flags`. No flag is ever dropped to get a verdict.

This module imports no other module of the project. region_float.py calls it before it reads the formats.
"""
VALUE = ("nnan", "ninf", "nsz", "nneg")
REWRITE = ("contract", "reassoc", "arcp", "afn")
# `fast` is a shorthand in LLVM IR. MIR prints these seven flags.
FAST = ("nnan", "ninf", "nsz", "arcp", "contract", "afn", "reassoc")
# The class bits that make a value poison: signaling and quiet NaN, negative and positive infinity.
CLASSES = {"nnan": 3, "ninf": 516}
# The flags that can make a result poison, and the mark of an instruction that has one of them and a rewrite flag.
POISON = (*CLASSES, "nneg")
CHECKED = "checked"
# The operand choice of `nsz`. The reader of the text cannot make this key.
FLIP = "nsz:flip"

INTEGERS = ("G_SITOFP", "G_UITOFP")
SIGNS = ("G_FNEG", "G_FABS")
ARITHMETIC = ("G_FADD", "G_FSUB", "G_FMUL", "G_FDIV", "G_FSQRT", "G_FMA", "G_FPEXT", "G_FPTRUNC", "G_FCANONICALIZE")
EXTREMA = ("G_FMINNUM", "G_FMAXNUM", "G_FMINNUM_IEEE", "G_FMAXNUM_IEEE", "G_FMINIMUM", "G_FMAXIMUM",
           "G_FMINIMUMNUM", "G_FMAXIMUMNUM")
# The flags with a stated meaning. A pair that is not here is a gap:
# - `nsz` on a minimum or maximum has a text of its own: two zeros of one sign keep the sign.
# - `nsz` on G_SELECT: one text names the operands and another one only the result.
# - `nsz` on G_FCOPYSIGN: the text does not say if the sign operand is an operand in this sense.
# - G_FMAD has an intermediate result, and no text says if a flag applies to it.
LEGAL = {
    **{k: ("nnan", "ninf", "nsz", *REWRITE) for k in (*ARITHMETIC, *SIGNS)},
    **{k: ("nnan", "ninf", *REWRITE) for k in (*EXTREMA, "G_FCOPYSIGN")},
    "G_FCMP": ("nnan", "ninf", "nsz", "contract", "arcp", "afn"),
    "G_SELECT": ("nnan", "ninf", *REWRITE),
    "G_SITOFP": ("nnan", "ninf", "nsz", *REWRITE),
    "G_UITOFP": ("nnan", "ninf", "nsz", "nneg", *REWRITE),
    "G_FMAD": REWRITE,
}
WITHOUT_EFFECT = {"G_FCMP": ("nsz", "contract", "arcp", "afn")}


class Gap(Exception):
    """A flag without a stated meaning."""


def flagged(ins):
    """This module must read the instruction."""
    return bool(ins["flags"]) and ins["opKey"].split(" ")[0] in LEGAL


def expands(ins):
    """The instruction has a value flag with an effect, so several instructions read its operands."""
    key = ins["opKey"].split(" ")[0]
    return flagged(ins) and bool(set(VALUE) & set(ins["flags"]) - set(WITHOUT_EFFECT.get(key, ())))


def expanded(graph):
    """(graph without FP flags, licence). The licence maps the name of an instruction to its rewrite flags and `checked`."""
    if not any(map(flagged, graph["instrs"])):
        return graph, {}
    steps, licence = {}, {}
    for ins in graph["instrs"]:
        steps[ins["id"]] = [ins]
        if flagged(ins):
            steps[ins["id"]], rewrites = instruction(ins)
            if rewrites:
                # The operation itself has the licence, not the instructions around it.
                checked = (CHECKED,) if set(POISON) & set(ins["flags"]) else ()
                licence[operation_name(steps[ins["id"]], ins)] = (*rewrites, *checked)
    return dict(graph, instrs=[x for ins in graph["instrs"] for x in steps[ins["id"]]],
                blocks=[dict(b, instrs=[x["id"] for i in b["instrs"] for x in steps[i]]) for b in graph["blocks"]]), licence


def operation_name(steps, ins):
    return next(x["id"] for x in steps if x["opKey"] == ins["opKey"])


def without_flag_mark(effects):
    """The reader stops at the flags of G_SELECT, so it did not test the types. region_float.py must do that."""
    if effects and effects.get("unknowns") == ["unmodeled-flag"]:
        return dict(effects, unknowns=["unmodeled-type"])
    return effects


def instruction(ins):
    """(instructions, rewrite flags) for one flagged instruction. The last one has the name of `ins`."""
    key, *extra = ins["opKey"].split(" ")
    flags = set(ins["flags"])
    if wrong := sorted(flags - set(LEGAL[key])):
        raise Gap(f"fp-flags: {wrong[0]} on {key}")
    # The position of an undef operand is in the key, so its class has no register.
    if len(ins["defs"]) != 1 or ins["writes"] or any(x.startswith("undef:") for x in extra):
        raise Gap("fp-flags: form of " + key)
    flags -= set(WITHOUT_EFFECT.get(key, ()))
    rewrites = tuple(f for f in REWRITE if f in flags)
    mask = sum(m for f, m in CLASSES.items() if f in flags)
    steps, reads, (out,) = [], ins["reads"], ins["defs"]

    def step(op, ty, *operands, flags=(), name=None):
        name = name or f"{ins['id']}.{len(steps)}"
        steps.append(dict(ins, id=name, opKey=op, flags=list(flags), defs=[ty], reads=list(operands), effects=None,
                          valueIdentity="structural"))
        return {"def": name + "#0", "type": ty}

    signs = "nsz" in flags
    if signs and key not in INTEGERS:
        reads = [step(FLIP, r["type"], r) for r in reads]
    guards = mask or "nneg" in flags
    late = signs and key in INTEGERS
    last = ins["id"] if not guards and not late else f"{ins['id']}.value"
    steps.append(dict(ins, id=last, flags=[], reads=reads, effects=without_flag_mark(ins["effects"])))
    value = {"def": last + "#0", "type": out}
    if late:
        value = step(FLIP, out, value, name=None if guards else ins["id"])
    if not guards:
        return steps, rewrites
    tested = [value] if key == "G_SELECT" else [
        *(ins["reads"] if key not in INTEGERS else ()), *([value] if key != "G_FCMP" else ())]
    bad = [step(f"G_IS_FPCLASS {mask}", "i1", r) for r in tested] if mask else []
    if "nneg" in flags:
        operand, = ins["reads"]
        digits = (int(operand["type"][1:]) + 3) // 4
        bad.append(step("G_ICMP:slt", "i1", operand, dict(imm="0" * digits, type=operand["type"])))
    total = bad[0]
    for b in bad[1:]:
        total = step("G_OR", "i1", total, b)
    condition = step("G_ADD", "i1", total, total, flags=["nuw"])
    step("G_SELECT", out, condition, value, value, name=ins["id"])
    return steps, rewrites


# Licences. A search only proposes a rewrite. The claim is about `GMIR.Licence.Step`.


def common(licences, *names):
    """The rewrite flags that each named instruction has. A missing entry has none."""
    return tuple(f for f in REWRITE if all(f in licences.get(n, ()) for n in names))


__all__ = ["CHECKED", "FAST", "FLIP", "Gap", "LEGAL", "REWRITE", "VALUE", "common", "expanded", "expands", "flagged"]
