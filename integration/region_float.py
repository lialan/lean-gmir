"""Floating-point formats, constants and NaN choices: import, Lean text, echo and execution.

`FPProgram` extends `region_choice.ChoiceProgram` with the sites of GMIR/FPProgram.lean:

    ("cast", a, b, dst, src, tmp)     G_FPEXT or G_FPTRUNC from format a to format b
    ("canon", f, dst, src, tmp)       G_FCANONICALIZE
    ("arith", op, f, dst, a, b, tmp)  G_FADD, G_FSUB, G_FMUL or G_FDIV
    ("root", f, dst, src, tmp)        G_FSQRT
    ("castIn", i, o, a, b, dst, src, tmp)   `cast` and `canon` with the input mode i and the output mode o,
    ("canonIn", i, o, f, dst, src, tmp)     if one of the two is not `ieee`
    ("fused", k, f, dst, a, b, c, tmp)   G_FMA or G_FMAD
    ("extreme", op, f, dst, a, b, tmp)   one of the eight minimum and maximum operations
    ("flip", f, dst, src, tmp)        the choice of `nsz`: a zero can have the other sign

`tmp` is a register that MIR does not have. It holds the choice number. The sign operations, the
constants and G_BITCAST are bit operations: they have the instructions of region_program.py.

Rules of this module:

* The low-level type of a register identifies the format. `f16` and `bf16` are different. `s16` and
  `i16` identify no format, so an FP operation on them has no meaning here (29A02). Exactly one
  format of this model has 32 bits, and one has 64 bits, so `s32` and `s64` are sufficient there.
* A constant is read as text, with integers. No value goes through a host float (A1).
* A conversion, G_FCANONICALIZE, an arithmetic operation, G_FSQRT and G_FCMP need a function whose snapshot shows
  the environment. A dynamic mode, `strictfp` or a missing IR function is a gap. For a conversion between two
  formats and for G_FCANONICALIZE, the denormal modes become a part of the program, so a proof about one mode is
  not a proof about another one. The others (`DEFAULT_ONLY`) have a meaning in the default modes only, and another
  denormal mode is a gap. G_FCMP is in this rule because a mode that flushes inputs compares a subnormal value as
  zero. G_IS_FPCLASS, G_FCOPYSIGN and the other bit operations need no environment (LangRef.md,
  `llvm.is.fpclass` and "Behavior of Floating-Point NaN values").
* An instruction that reads or changes the environment is a gap, also if nothing uses its result.
* float_flags.py writes a value flag (`nnan`, `ninf`, `nsz`, `nneg`) as instructions of this model. A function with
  a rewrite flag (`contract`, `reassoc`, `arcp`, `afn`) has a licence, and the production path gives no verdict.
  The choice of `nsz` is in `DEFAULT_ONLY` too.

Production path: `projected` rewrites the graph of one function. Generation and strict replay both
call it, in `region_replay.project`. The sign operations, G_FCONSTANT and G_BITCAST become integer
instructions, so a function without another FP operation gets a normal function verdict. The claim
about that `Program` is the claim of GMIR/FPProgram.lean (`fpProgram_det`). G_FCMP, G_IS_FPCLASS and
G_FCOPYSIGN are deterministic and have an expression of their own (float_ops.py), so they get a verdict too.
The same applies to the integer conversions of region_convert.py: `expanded` writes one with a bf16 side as
a sequence.

WAITS FOR 2.6 C2: production proof, refutation and strict replay for programs with choices. G_FPEXT,
G_FPTRUNC, G_FCANONICALIZE or another operation of ARITHMETIC stays an unmodeled operation there, and it
blocks each function verdict. WAITS FOR 2.9 A3: denormal modes of arithmetic and G_FCMP, and a wide integer to
bf16. WAITS FOR 2.9 D1: vectors. WAITS FOR 29G: a source for the rounding of G_FMA and G_FMAD in bf16.

Semantic sources: see GMIR/FPSemantics.lean and docs/phase29/formats.md.
"""
from fractions import Fraction
from math import isqrt
import re
from typing import NamedTuple

import float_boundary
import float_flags
import float_fused
import float_ops
from float_fused import EXTREMA, FUSED
from mir import Invalid
# region_graph puts region_core on the path, so it comes before region_choice.
from region_graph import check_operands, effects as effects_of, flags_of, integer, opcode_table, read_functions
from region_graph import graph_of as integer_graph
import float_env
import region_choice
import region_convert
import region_vector
from region_choice import UNDEF, ChoiceProgram, lean_site
from region_program import Program, Unsupported, echo_inst, echo_term, lean_list, lean_term, width


class Format(NamedTuple):
    """`GMIR.FPFormat`. `keyword` is the type name of LLVM IR."""
    name: str
    keyword: str
    lean: str
    width: int
    frac: int

    @property
    def top(self):
        return (1 << (self.width - 1 - self.frac)) - 1

    @property
    def bias(self):
        return self.top >> 1

    @property
    def coins(self):
        return self.frac + 2

    @property
    def signbit(self):
        return 1 << (self.width - 1)

    def sign(self, x):
        return x >> (self.width - 1) & 1

    def exponent(self, x):
        return x >> self.frac & self.top

    def fraction(self, x):
        return x & ((1 << self.frac) - 1)

    def nan(self, sign, quiet, payload):
        return sign << (self.width - 1) | self.top << self.frac | quiet << (self.frac - 1) | payload

    def is_nan(self, x):
        return self.exponent(x) == self.top and self.fraction(x) != 0

    def quiet(self, x):
        return x >> (self.frac - 1) & 1

    def payload(self, x):
        return x & ((1 << (self.frac - 1)) - 1)

    def value(self, x):
        """The exact value of a finite pattern."""
        e = self.exponent(x)
        units = self.fraction(x) | (1 << self.frac if e else 0)
        size = Fraction(units) * Fraction(2) ** (max(e, 1) - self.bias - self.frac)
        return -size if self.sign(x) else size

    def class_bit(self, x):
        """The bit of `FPClassTest`."""
        negative = self.sign(x)
        if self.is_nan(x):
            return 2 if self.quiet(x) else 1
        if self.exponent(x) == self.top:
            return 4 if negative else 512
        if self.exponent(x):
            return 8 if negative else 256
        if self.fraction(x):
            return 16 if negative else 128
        return 32 if negative else 64


HALF = Format("f16", "half", ".half", 16, 10)
BFLOAT = Format("bf16", "bfloat", ".bfloat", 16, 7)
SINGLE = Format("f32", "float", ".single", 32, 23)
DOUBLE = Format("f64", "double", ".double", 64, 52)
FORMATS = {f.name: f for f in (HALF, BFLOAT, SINGLE, DOUBLE)}
# The formats that a type without a format still identifies, because no other format has the width.
UNIQUE = {"i32": SINGLE, "i64": DOUBLE}

# G_FADD and the others: the name in `GMIR.FPOp`.
BINARY = {"G_FADD": "add", "G_FSUB": "sub", "G_FMUL": "mul", "G_FDIV": "div"}
# The operations that have a choice: a NaN result, or the sign of a zero.
ARITHMETIC = ("G_FPEXT", "G_FPTRUNC", "G_FCANONICALIZE", *BINARY, "G_FSQRT", *FUSED, *EXTREMA, float_flags.FLIP)
COMPARISONS = ("G_FCMP", "G_IS_FPCLASS")
# These operations read or write subnormal values, and GMIR has their meaning in the default denormal modes only.
DEFAULT_ONLY = (*BINARY, "G_FSQRT", *FUSED, *EXTREMA, "G_FCMP", float_flags.FLIP)
OPERATIONS = (*ARITHMETIC, *COMPARISONS, "G_FCOPYSIGN", "G_FNEG", "G_FABS", "G_FCONSTANT", "G_BITCAST",
              *region_convert.KEYS)
# These operations move or resize bits. They have the same meaning for a register with an FP type.
TRANSPARENT = ("COPY", "G_TRUNC", "G_ZEXT", "G_ANYEXT", "G_IMPLICIT_DEF", "IMPLICIT_DEF", "G_FREEZE", "G_SELECT", "phi")
NO_EFFECTS = effects_of()


# Formats and constants


def format_of(ty):
    """The format that a low-level type identifies. A type is not evidence for more than its text."""
    found = FORMATS.get(ty) or UNIQUE.get(ty)
    if found is None:
        if re.fullmatch(r"[is]16|<.* x [is]16>", ty):
            raise Unsupported("fp-format-unknown: a 16-bit type without a format")
        raise Unsupported("unmodeled-type")
    return found


def rounded(f, value, sign):
    """The pattern of an exact value: round to nearest, ties to even."""
    size = abs(value)
    if not size:
        return sign << (f.width - 1)
    e = size.numerator.bit_length() - size.denominator.bit_length()
    e -= Fraction(2) ** e > size
    unit = max(e, 1 - f.bias) - f.frac
    scaled = size / Fraction(2) ** unit
    units = scaled.numerator // scaled.denominator
    rest = scaled - units
    units += rest > Fraction(1, 2) or rest == Fraction(1, 2) and units & 1
    # `units` has the hidden bit for a normal value, so the sum also carries into the exponent.
    found = units + (max(e, 1 - f.bias) + f.bias - 1 << f.frac)
    return sign << (f.width - 1) | min(found, f.top << f.frac)


def nearest(f, value, sign):
    """The pattern of a constant. LangRef.md does not permit an underflow to zero or an overflow to infinity."""
    found = rounded(f, value, sign)
    if f.exponent(found) == f.top or value and not found & ~f.signbit:
        raise Unsupported("fp-constant: overflow or underflow")
    return found


def constant(f, text):
    """The pattern of an LLVM IR constant of format `f`. LangRef.md, "Floating-point constants"."""
    digits = f.width // 4
    if m := re.fullmatch(r"f0x([0-9A-Fa-f]+)", text):
        if len(m[1]) != digits:
            raise Unsupported("fp-constant: digits")
        return int(m[1], 16)
    legacy = {"half": "0xH", "bfloat": "0xR"}.get(f.keyword)
    if legacy and re.fullmatch(legacy + "[0-9A-Fa-f]{4}", text):
        return int(text[3:], 16)
    if f in (SINGLE, DOUBLE) and re.fullmatch("0x[0-9A-Fa-f]{16}", text):
        bits = int(text, 16)
        if f is DOUBLE:
            return bits
        # The old form writes a float as the double with the same value.
        if DOUBLE.exponent(bits) == DOUBLE.top:
            if DOUBLE.fraction(bits):
                raise Unsupported("fp-constant: a NaN in the legacy double form")
            return DOUBLE.sign(bits) << 31 | SINGLE.top << SINGLE.frac
        found = nearest(f, DOUBLE.value(bits), DOUBLE.sign(bits))
        if SINGLE.value(found) != DOUBLE.value(bits):
            raise Unsupported("fp-constant: not a float value")
        return found
    if m := re.fullmatch(r"([+-])(inf|qnan|(s?)nan\(0x([0-9A-Fa-f]+)\))", text):
        sign = int(m[1] == "-")
        if m[2] == "inf":
            return sign << (f.width - 1) | f.top << f.frac
        payload, quiet = int(m[4], 16) if m[4] else 0, int(not m[3])
        if payload >> (f.frac - 1) or not quiet and not payload:
            raise Unsupported("fp-constant: NaN payload")
        return f.nan(sign, quiet, payload)
    if m := re.fullmatch(r"([+-]?)(\d+)\.(\d*)(?:[eE]([+-]?\d{1,4}))?", text):
        value = Fraction(int(m[2] + m[3])) * Fraction(10) ** (int(m[4] or 0) - len(m[3]))
        return nearest(f, value, int(m[1] == "-"))
    if m := re.fullmatch(r"([+-]?)0x([0-9A-Fa-f]+)\.([0-9A-Fa-f]*)p([+-]?\d{1,5})", text):
        value = Fraction(int(m[2] + m[3], 16)) * Fraction(2) ** (int(m[4]) - 4 * len(m[3]))
        return nearest(f, value, int(m[1] == "-"))
    raise Unsupported("fp-constant: " + text[:40])


# Environment


def environment(text, name, conversion=False, default=False):
    """None if the snapshot shows the FP environment of the function, else the gap. See float_env.py.

    `conversion` is for the operations of region_convert.py. They need the default rounding mode and no
    permission, but their result is the same in each denormal mode and IEEE mode: a rounded integer is never
    subnormal, and a subnormal operand gives the integer of a zero (`fromInteger_normal` and `toInt_small` in GMIR/FPInteger.lean).
    `default` is for the operations of DEFAULT_ONLY: a denormal mode that is not the default one is also a gap.
    """
    try:
        modes = float_env.read(text, name, conversion)
    except Unsupported as exc:
        return str(exc)
    return other_mode(modes) if default else None


def other_mode(modes):
    """The gap of an operation of DEFAULT_ONLY in the environment `modes`, or None in the default one."""
    return None if modes == float_env.Modes() else "fp-environment: a denormal mode that is not the default one"


# Import


def bits(ty):
    """The integer type with the bits of a scalar FP type. Other types do not change."""
    return f"i{FORMATS[ty].width}" if ty in FORMATS else ty


def erased(value):
    """Replace each FP type of a graph fragment. The opcode keys do not change."""
    if isinstance(value, dict):
        return {k: bits(v) if k == "type" else [bits(x) for x in v] if k == "defs" else
                v if k == "origin" else erased(v) for k, v in value.items()}
    return [erased(x) for x in value] if isinstance(value, list) else value


def plain_form(ins):
    """An instruction whose only gap is an FP type, and which this module can read."""
    effects = ins["effects"] or {}
    return not any(v for k, v in effects.items() if k != "unknowns") and set(effects.get("unknowns", ())) <= {
        "unmodeled-type", "unmodeled-opcode"}


def declared(graph):
    """The graph with the declared format of each register that has one definition in its instruction.

    The reader gives such a register the integer type of its width (`region_graph.FLOATS`). The first printed type
    of the instruction is the type of the definition: a definition without a printed type has no integer type here.
    """
    formats = {}
    for ins in graph["instrs"]:
        printed = ins["origin"]["types"]
        if len(ins["defs"]) == 1 and printed and printed[0] in FORMATS and ins["defs"][0] == bits(printed[0]):
            formats[ins["id"] + "#0"] = printed[0]
    if not formats:
        return graph

    def read(r, copy):
        return dict(r, type=formats.get(r["def"], r["type"]) if "def" in r else copy or r["type"])
    instrs = []
    for ins in graph["instrs"]:
        own = formats.get(ins["id"] + "#0")
        # A copy from a physical register reads the bits as the type of its result.
        copy = own if ins["opKey"] == "COPY" else None
        instrs.append(dict(ins, defs=[own] if own else ins["defs"], reads=[read(r, copy) for r in ins["reads"]],
                           writes=[dict(w, value=read(w["value"], None)) for w in ins["writes"]]))
    return dict(graph, instrs=instrs)


def without_flags(graph):
    """(graph with the declared formats, licence) of float_flags.py. A flag without a stated meaning is a gap.

    The formats come first: float_flags.py writes a class test or a choice with the type of the operand.
    All operands of ONE instruction with an undefined register share a value (region_choice.py). A value flag gives several
    instructions, and each one would have a value of its own. So this form is a gap too.
    """
    if flagged := [ins for ins in graph["instrs"] if float_flags.expands(ins)]:
        always, sometimes = region_choice.undefined_values(graph)
        for ins in flagged:
            if any(region_choice.source(r) in always | sometimes for r in ins["reads"]):
                raise Unsupported("fp-flags: undefined operand of " + ins["opKey"])
    try:
        return float_flags.expanded(declared(graph))
    except float_flags.Gap as exc:
        raise Unsupported(str(exc)) from exc


def imported(graph):
    """The graph with integer types, and (operation, formats, constant) for each FP instruction.

    `graph` is a result of `without_flags`, so it has the declared formats."""
    found, instrs, views, helpers = {}, [], {}, {}
    order = {ins["id"]: k for k, ins in enumerate(graph["instrs"])}
    for ins in graph["instrs"]:
        key, *extra = ins["opKey"].split(" ")
        reads, name = ins["reads"], ins["id"]
        types = [*ins["defs"], *(r["type"] for r in reads), *(w["value"]["type"] for w in ins["writes"])]
        for place, ty in [(r.get("loc"), r["type"]) for r in reads] + [
                (w["location"], w["value"]["type"]) for w in ins["writes"]]:
            if place:
                views.setdefault(place, set()).add(bits(ty))
        new = erased(ins)
        if reason := float_env.limit(key):
            # The instruction stays, and its effect names the limit. No program can have this effect.
            old = ins["effects"] or {}
            new.update(valueIdentity="unique", effects=dict(old, unknowns=[reason, *(
                u for u in old.get("unknowns", ()) if u not in ("unmodeled-type", "unmodeled-opcode"))]))
            found[name] = "limit", (), reason
        elif key in OPERATIONS:
            if ins["flags"]:
                raise Unsupported("fp-flags: " + key)
            if any(map(UNDEF.fullmatch, extra)):
                raise Unsupported("fp-undef-operand: " + key)
            if vector := region_vector.untyped(ins["opKey"]):
                # `region_vector.lower` gave this operation one result for each lane. Its vector types name the gap.
                whole, operands, out = vector
                if plain_form(ins) and len(out) == 1 and not ins["writes"]:
                    operation(key, whole.split(" ")[1:], out[0], operands, ins["origin"]["types"])
                raise Unsupported("unmodeled-opcode")
            if not plain_form(ins) or len(ins["defs"]) != 1 or ins["writes"]:
                raise Unsupported("unmodeled-opcode")
            found[name] = operation(key, extra, ins["defs"][0], [r["type"] for r in reads], ins["origin"]["types"])
            new.update(opKey="fp", effects=None, valueIdentity="structural")
            if key in COMPARISONS and found[name][1] == (BFLOAT,):
                helpers[name] = upper_half(new, order)
                instrs += helpers[name]
        elif any(t in FORMATS for t in types) or any(
                m[2] in FORMATS for m in map(UNDEF.fullmatch, extra) if m):
            if key not in TRANSPARENT or ins["flags"]:
                raise Unsupported(float_boundary.reason(ins["opKey"]))
            if key == "COPY" and len(set(types)) != 1:
                raise Unsupported("fp-format-change: COPY")
            if key == "G_SELECT" and len(set(types) - {"i1"}) != 1:
                raise Unsupported("fp-format-change: G_SELECT")
            new["opKey"] = " ".join([key, *(f"undef:{m[1]}:{bits(m[2])}:{m[3]}" if (m := UNDEF.fullmatch(x)) else x
                                            for x in extra)])
            if not extra and key != "phi" and key not in region_choice.SITES and key != "IMPLICIT_DEF" and plain_form(ins):
                if key != "COPY":
                    if key not in opcode_table()["operations"] or not all(
                            map(integer, [*new["defs"], *(r["type"] for r in new["reads"])])):
                        raise Unsupported("unmodeled-type")
                    check_operands(key, new["defs"], [r["type"] for r in new["reads"]])
                new.update(effects=None, valueIdentity="structural")
        instrs.append(new)
    # The reader reports an FP type of a physical copy, and two types of one location. The bits decide.
    unknowns = [u for u in graph["unknowns"] if not (
        u["kind"] == "unmodeled-type" and u["detail"] in FORMATS or
        u["kind"] == "register-view" and len(views.get(u["detail"], "??")) == 1)]
    whole = {k: v if k in ("instrs", "unknowns") else erased(v) for k, v in graph.items()}
    if helpers:
        whole["blocks"] = [dict(b, instrs=[x for i in b["instrs"] for x in (*(h["id"] for h in helpers.get(i, ())), i)])
                           for b in graph["blocks"]]
    return dict(whole, instrs=instrs, unknowns=unknowns), found


def upper_half(ins, order):
    """Replace each `bf16` operand of `ins` by the `f32` pattern with the same value. Return the new instructions.

    `class_bfloat` and `units_bfloat` in GMIR/FPCompare.lean state that the class and the value do not change.
    The new instructions have the order of the definitions, so exchanged operands do not exchange them.
    """
    made, seen = [], {}
    for r in sorted(ins["reads"], key=lambda r: order.get(r.get("def", "").split("#")[0], -1)):
        key = tuple(sorted(r.items()))
        if key not in seen:
            wide, high = (f"{ins['id']}.{len(seen)}.{x}" for x in ("zext", "shl"))
            common = dict(ins, flags=[], writes=[], effects=None, defs=["i32"])
            made.append(dict(common, id=wide, opKey="G_ZEXT", reads=[r]))
            made.append(dict(common, id=high, opKey="G_SHL", reads=[
                {"def": wide + "#0", "type": "i32"}, dict(imm="00000010", type="i32")]))
            seen[key] = {"def": high + "#0", "type": "i32"}
    ins["reads"] = [seen[tuple(sorted(r.items()))] for r in ins["reads"]]
    return made


def lowered(ins, op, formats, value):
    """The integer instruction with the meaning of a bit operation. `ins` has integer types.

    `neg_xor`, `abs_and` and `sign_masks` in GMIR/FPProgram.lean state the meaning. The operations of
    float_ops.py keep their own key.
    """
    ty, = ins["defs"]
    if op in COMPARISONS or op == "G_FCOPYSIGN":
        return dict(ins, opKey=op if value is None else f"{op}:{value}", effects=None, valueIdentity="structural")
    if op == "G_BITCAST":
        key, literals = "COPY", []
    elif op == "G_FCONSTANT":
        key, literals = "const", [value]
    elif op == "G_FNEG":
        key, literals = "G_XOR", [formats[0].signbit]
    else:
        key, literals = "G_AND", [formats[0].signbit - 1]
    more = [dict(imm=format(x, f"0{(width(ty) + 3) // 4}x"), type=ty) for x in literals]
    return dict(ins, opKey=key, reads=[*ins["reads"], *more], effects=None, valueIdentity="structural")


def has_float(ins):
    """The instruction is an operation of this module, or a value of it has an FP type."""
    types = [*ins["defs"], *(r["type"] for r in ins["reads"]), *(w["value"]["type"] for w in ins["writes"])]
    key = ins["opKey"].split(" ")[0]
    return float_flags.flagged(ins) or key in OPERATIONS or float_env.limit(key) is not None or any(t in FORMATS for t in types)


def unknown_environment():
    return "fp-environment-unknown: no snapshot"


def projected(doc, gap=unknown_environment, conversion_gap=unknown_environment):
    """The graph of the production path. A graph with an FP form that this module cannot read is unchanged.

    An operation of ARITHMETIC keeps the effect `unmodeled-opcode`. Its key names the formats, because the
    types do not. The same applies to an integer conversion if `conversion_gap()` is a reason (`environment`
    with `conversion`). Without a reason, `expanded` gives the instructions of a conversion with a bf16 side.
    `gap()` is the result of `environment` with `default`. Only a function with G_FCMP needs it here.
    An instruction that reads or changes the environment has the effect of `float_env.limit`, so it is never
    removed and the report names it.
    """
    if not any(map(has_float, declared(doc)["instrs"])):
        return doc
    source = doc
    try:
        doc, licence = without_flags(doc)
        whole, found = imported(doc)
    except (Unsupported, Invalid):
        return source
    if licence:
        # The claim of GMIR/FPLicence.lean is not the claim about two programs.
        return source
    kinds = {op for op, *_ in found.values()}
    if "G_FCMP" in kinds and gap():
        return source
    blocked = not kinds.isdisjoint(region_convert.KEYS) and conversion_gap()
    instrs, effects = [], {i["id"]: i["effects"] or NO_EFFECTS for i in doc["instrs"]}
    for ins in whole["instrs"]:
        op, formats, value = found.get(ins["id"], (None, (), None))
        if op in region_convert.KEYS and not blocked:
            ins = dict(ins, opKey=op, effects=None, valueIdentity="structural")
        elif op in ARITHMETIC or op in region_convert.KEYS:
            ins = dict(ins, opKey=":".join([op, *(f.name for f in formats)]), valueIdentity="unique",
                       effects=dict(effects[ins["id"]], unknowns=["unmodeled-opcode"]))
        elif op and op != "limit":
            ins = lowered(ins, op, formats, value)
        instrs.append(ins)
    whole = dict(whole, instrs=instrs)
    return whole if blocked else expanded(whole, found)


def through_single(op, formats):
    """An integer conversion with a bf16 side. `region_convert.bfloat_steps` gives its instructions."""
    return op in region_convert.KEYS and BFLOAT in formats


def expanded(graph, found):
    """The graph with a sequence for each conversion with a bf16 side. The production path and `FPProgram` use it."""
    steps = {ins["id"]: region_convert.bfloat_steps(ins, found[ins["id"]][0])
             if ins["id"] in found and through_single(*found[ins["id"]][:2]) else [ins] for ins in graph["instrs"]}
    return dict(graph, instrs=[x for ins in graph["instrs"] for x in steps[ins["id"]]],
                blocks=[dict(b, instrs=[x["id"] for i in b["instrs"] for x in steps[i]]) for b in graph["blocks"]])


def operation(key, extra, out, types, printed=()):
    """(operation, formats, constant). It rejects each form without a stated meaning.

    `printed` has the types as the text gives them. There `s32` and `i32` are different.
    """
    if key == "G_FCONSTANT":
        word, _, text = " ".join(extra).partition(" ")
        f = next((f for f in FORMATS.values() if f.keyword == word), None)
        if types or f is None or not text:
            raise Unsupported("fp-constant: " + " ".join(extra)[:40])
        # The keyword names the format. A register type with another format contradicts it.
        if out not in (f.name, f"i{f.width}"):
            raise Unsupported("fp-format-mismatch: constant")
        return key, (f,), constant(f, text)
    if key in COMPARISONS or key == "G_FCOPYSIGN" or key in BINARY or key in FUSED or key in EXTREMA:
        return numeric(key, extra, out, types)
    if extra or len(types) != 1:
        raise Unsupported("unmodeled-opcode")
    if key in region_convert.KEYS:
        whole, fp = region_convert.sides(key, out, types[0])
        f = format_of(fp)
        if not integer(whole) or not region_convert.legal(key, width(bits(out)), width(bits(types[0]))):
            raise Unsupported("operand-type")
        if f is BFLOAT and key in region_convert.FROM_INTEGER and width(whole) > region_convert.BFLOAT_INTEGER:
            raise Unsupported("fp-conversion: integer to bf16")  # WAITS FOR 2.9 A3
        return key, (f,), None
    if key == "G_BITCAST":
        if not all(integer(bits(t)) for t in (out, types[0])) or bits(out) != bits(types[0]):
            raise Unsupported("unmodeled-type")
        # MachineVerifier.cpp: "bitcast must change the type".
        if out == types[0] and (len(printed) != 2 or printed[0] == printed[1]):
            raise Unsupported("fp-bitcast: the type does not change")
        return key, (), None
    # The operand is first: `<2 x s16>` has no format, and that is a stronger reason than its shape.
    a, b = format_of(types[0]), format_of(out)
    if key in ("G_FNEG", "G_FABS", "G_FCANONICALIZE", "G_FSQRT", float_flags.FLIP):
        if a != b:
            raise Unsupported("fp-format-mismatch: " + key)
        return key, (a,), None
    if not (a.width < b.width if key == "G_FPEXT" else a.width > b.width):
        raise Unsupported("operand-type")
    return key, (a, b), None


def numeric(key, extra, out, types):
    """`operation` for a comparison, a class test, G_FCOPYSIGN and an operation of BINARY, FUSED or EXTREMA."""
    if len(types) != (1 if key == "G_IS_FPCLASS" else 3 if key in FUSED else 2):
        raise Unsupported("unmodeled-opcode")
    if key in FUSED or key in EXTREMA:
        if extra:
            raise Unsupported("unmodeled-opcode")
        f, *others = map(format_of, (out, *types))
        if any(g != f for g in others):
            raise Unsupported("fp-format-mismatch: " + key)
        # LangRef.md, "Floating-Point Semantics", names the IEEE formats. bf16 is not one of them.
        if key in FUSED and f is BFLOAT:
            raise Unsupported("fp-rounding-unknown: bf16")
        return key, (f,), None
    first, last = format_of(types[0]), format_of(types[-1])
    if key == "G_FCOPYSIGN" or key in BINARY:
        if extra:
            raise Unsupported("unmodeled-opcode")
        # The verifier has no rule that the sign operand of G_FCOPYSIGN has the format of the result.
        if format_of(out) != first or key in BINARY and first != last:
            raise Unsupported("fp-format-mismatch: " + key)
        return key, (first, last) if key == "G_FCOPYSIGN" else (first,), None
    if first != last:
        raise Unsupported("fp-format-mismatch: " + key)
    # GenericOpcode.md: the value for true depends on the target. For i1 there is only one.
    if out != "i1":
        raise Unsupported("fp-comparison-result: " + out)
    m = re.fullmatch(r"floatpred\((\w+)\)" if key == "G_FCMP" else r"(\d+)", " ".join(extra))
    if not m or not float_ops.known(f"{key}:{m[1]}"):
        raise Unsupported("unmodeled-opcode")
    return key, (first,), m[1]


class Flush(NamedTuple):
    """`GMIR.Flush`."""
    name: str
    lean: str

    def zero(self, f, x):
        return x & f.signbit if self.name == "preservesign" else 0

    def flushes(self, f, x):
        return self.name != "ieee" and not f.exponent(x) and f.fraction(x) != 0


IEEE = Flush("ieee", ".ieee")
FLUSHES = {f.name: f for f in (IEEE, Flush("preservesign", ".preserveSign"), Flush("positivezero", ".positiveZero"))}


def flush(kind):
    if kind not in FLUSHES:
        raise Unsupported("fp-environment: the denormal mode is " + kind)
    return FLUSHES[kind]


def site(op, formats, modes, *registers):
    """The instruction of a conversion or of G_FCANONICALIZE in the environment `modes`."""
    i, o = flush(modes.of(formats[0].name).input), flush(modes.of(formats[-1].name).output)
    if op == "G_FCANONICALIZE" and i is IEEE and o is not IEEE:
        # LangRef.md does not decide between "may be flushed" (denormal_fpenv) and "will be flushed" (canonicalize).
        raise Unsupported("fp-environment: G_FCANONICALIZE with an output flush only")
    key = "canon" if op == "G_FCANONICALIZE" else "cast"
    if i is IEEE and o is IEEE:
        return (key, *formats, *registers)
    return (key + "In", i, o, *formats, *registers)


class FPProgram(ChoiceProgram):
    """One side as `GMIR.FPProgram`. `modes` is the result of `float_env.read`, or the reason of a gap.
    `conversion_gap` is the result of `environment` with `conversion`."""

    def __init__(self, graph, modes="fp-environment-unknown: no snapshot", names=None, order=None,
                 conversion_gap="fp-environment-unknown: no snapshot"):
        graph, self.licence = without_flags(graph)
        graph, self.floating = imported(graph)
        self.modes = modes
        for op, _, reason in self.floating.values():
            if op == "limit":
                raise Unsupported(reason)
        used = {op for op, *_ in self.floating.values()}
        if isinstance(modes, str) and used & {*ARITHMETIC, "G_FCMP"}:
            raise Unsupported(modes)
        if used & set(DEFAULT_ONLY) and (reason := other_mode(modes)):
            raise Unsupported(reason)
        if conversion_gap and used & set(region_convert.KEYS):
            raise Unsupported(conversion_gap)
        graph = expanded(graph, self.floating)
        self.floating = {i: x for i, x in self.floating.items() if not through_single(*x[:2])}
        self.sizes = {}
        super().__init__(graph, names, order)

    def instructions(self, ins):
        found = self.sequence(ins)
        self.sizes[ins["id"]] = len(found)
        return found

    def sequence(self, ins):
        """The sites of undefined operands, then the operation."""
        if ins["id"] not in self.floating:
            return super().instructions(ins)
        op, formats, value = self.floating[ins["id"]]
        sites, reads = self.uses(ins["id"], ins["reads"])
        if op in region_convert.KEYS:
            ins = dict(ins, opKey=op, reads=reads, effects=None, valueIdentity="structural")
            return [*sites, Program.instruction(self, ins)]
        if op not in ARITHMETIC:
            return [*sites, Program.instruction(self, lowered(dict(ins, reads=reads), op, formats, value))]
        dst, atoms = self.names[ins["id"] + "#0"], [self.atom(r) for r in reads]
        if any(a[0] != "in" for a in atoms):
            raise Unsupported("unmodeled-opcode")
        coins = (1 if op == float_flags.FLIP else float_fused.fused_coins(formats[0], FUSED[op]) if op in FUSED else
                 float_fused.extreme_coins(formats[0]) if op in EXTREMA else formats[-1].coins)
        tmp, sources = self.fresh(ins["id"] + "!nan", coins), [a[1] for a in atoms]
        if op in FUSED:
            return [*sites, ("fused", FUSED[op], *formats, dst, *sources, tmp)]
        if op in EXTREMA:
            return [*sites, ("extreme", EXTREMA[op], *formats, dst, *sources, tmp)]
        if op in BINARY:
            return [*sites, ("arith", BINARY[op], *formats, dst, *sources, tmp)]
        if op == "G_FSQRT":
            return [*sites, ("root", *formats, dst, *sources, tmp)]
        if op == float_flags.FLIP:
            return [*sites, ("flip", *formats, dst, *sources, tmp)]
        return [*sites, site(op, formats, self.modes, dst, *sources, tmp)]

    def echo(self):
        """The value that `FPProgram.json` prints."""
        return dict(schema="LeanFPProgram/v1", blocks=[
            dict(insts=[echo_site(i) for i in insts], term=echo_term(term)) for insts, term in self.blocks])

    def licences(self):
        """[block, position, flags] for each operation with a rewrite flag, in the order of the program.

        `checked` in the flags is not a permission: see float_flags.py.
        """
        rows = []
        for name, flags in self.licence.items():
            b, k = self.where[self.index[name], 0]
            rows.append([b, k + self.sizes[name] - 1, list(flags)])
        return sorted(rows)

    def lean(self):
        blocks = [f"⟨{lean_list(map(lean_fp, insts))}, {lean_term(term)}⟩" for insts, term in self.blocks]
        return f"⟨{lean_list(blocks)}, by decide +kernel⟩"

    def at(self, env):
        """`FPProgram.at`: the program that region_choice.py can execute."""
        return Compiled([([compiled(i, env) for i in insts], term) for insts, term in self.blocks])


class Compiled(NamedTuple):
    blocks: list


def is_fp(inst):
    return inst[0] in ("cast", "canon", "arith", "root", "castIn", "canonIn", "fused", "extreme", "flip")


def echo_site(inst):
    if is_fp(inst):
        return [x.name if isinstance(x, (Format, Flush)) else x for x in inst]
    return list(inst) if region_choice.is_site(inst) else echo_inst(inst)


def lean_fp(inst):
    if is_fp(inst):
        return "." + " ".join(x.lean if isinstance(x, (Format, Flush)) else "." + x if k and isinstance(x, str) else str(x)
                              for k, x in enumerate(inst))
    return f".base ({lean_site(inst)})"


def graph_of(text, name, side):
    return integer_graph(text, name, side).doc


def program_of(text, name, side="old"):
    """One side of a claim from raw snapshot text. The environment comes from the same text."""
    if not flags_of(read_functions(text)[name])["isSSA"]:
        raise Unsupported("expected SSA machine code")
    try:
        modes = float_env.read(text, name)
    except Unsupported as exc:
        modes = str(exc)
    return FPProgram(graph_of(text, name, side), modes, conversion_gap=environment(text, name, conversion=True))


# Execution. The results are untrusted: tests and searches use them, a proof never does.


class Env(NamedTuple):
    """`GMIR.FPEnv` with finite tables: (operation key, operand) to its extra payloads, and the name of a
    format to the (sign, payload) of its only canonical NaN. `zeros` and `signaling` are the open points of
    G_FMINNUM and G_FMAXNUM."""
    extra: dict = {}
    canonical: dict = {}
    zeros: bool = False
    signaling: bool = False


def nan_result(f, extra, ins, n):
    """`GMIR.nanResult`."""
    s, k = n & 1, n >> 3
    case = n >> 1 & 3
    if case in (1, 2) and k < len(ins):
        quiet, payload = ins[k]
        if case == 1:
            return f.nan(s, 1, payload)
        return f.nan(s, quiet, payload) if quiet or payload else f.nan(s, 1, 0)
    if case == 3 and k < 1 << (f.frac - 1) and k in extra:
        return f.nan(s, 1, k)
    return f.nan(s, 1, 0)


def cast_value(a, b, x):
    """`GMIR.castValue`: the correctly rounded value of a pattern that is not a NaN."""
    sign = a.sign(x)
    if a.exponent(x) == a.top:
        return sign << (b.width - 1) | b.top << b.frac
    return rounded(b, a.value(x), sign)


def cast_key(a, b):
    return f"{'G_FPEXT' if a.width < b.width else 'G_FPTRUNC'}:{a.name}:{b.name}"


def carried(a, b, payload):
    return payload << (b.frac - a.frac) if a.frac <= b.frac else payload >> (a.frac - b.frac)


class Cast(NamedTuple):
    """`GMIR.castIn`, and choice numbers that give each result once."""
    env: Env
    a: Format
    b: Format
    i: Flush = IEEE
    o: Flush = IEEE

    def __call__(self, x, n):
        if not self.a.is_nan(x):
            y = cast_value(self.a, self.b, self.i.zero(self.a, x) if self.i.flushes(self.a, x) else x)
            return self.o.zero(self.b, y) if self.o.flushes(self.b, y) and n & 1 else y
        return nan_result(self.b, self.extra(x), [(self.a.quiet(x), carried(self.a, self.b, self.a.payload(x)))], n)

    def extra(self, x):
        return self.env.extra.get((cast_key(self.a, self.b), x), ())

    def numbers(self, x):
        if not self.a.is_nan(x):
            return (0,) if self(x, 0) == self(x, 1) else (0, 1)
        every = [2 * case + s for s in (0, 1) for case in (0, 1, 2)]
        every += [8 * p + 6 + s for s in (0, 1) for p in self.extra(x)]
        return tuple({self(x, n): n for n in reversed(every)}.values())


class Canon(NamedTuple):
    """`GMIR.canonIn`."""
    env: Env
    f: Format
    i: Flush = IEEE
    o: Flush = IEEE

    def __call__(self, x, n):
        if not self.f.is_nan(x):
            y = self.i.zero(self.f, x) if self.i.flushes(self.f, x) else x
            return self.o.zero(self.f, y) if self.o.flushes(self.f, y) and n & 1 else y
        if self.f.name in self.env.canonical:
            # One constant of the target: the choice has no effect.
            s, p = self.env.canonical[self.f.name]
            return self.f.nan(s & 1, 1, self.f.payload(p))
        return self.f.nan(n & 1, 1, self.f.payload(x))

    def numbers(self, x):
        return (0,) if self(x, 0) == self(x, 1) else (0, 1)


def arithmetic(op, f, x, y):
    """`GMIR.FPFormat.arith` for two patterns that are not NaNs, from exact fractions. None is an invalid operation."""
    if op == "sub":
        op, y = "add", y ^ f.signbit
    a, b, sign = f.exponent(x) == f.top, f.exponent(y) == f.top, f.sign(x) ^ f.sign(y)
    infinity, zero = sign << (f.width - 1) | f.top << f.frac, sign << (f.width - 1)
    if op == "add":
        if a or b:
            return None if a and b and sign else x if a else y
        total = f.value(x) + f.value(y)
        return rounded(f, total, int(total < 0) if total or sign else f.sign(x))
    empty = [not v & ~f.signbit for v in (x, y)]
    if op == "mul":
        if a or b:
            return None if any(empty) else infinity
        return rounded(f, f.value(x) * f.value(y), sign)
    if a or b:
        return None if a and b else infinity if a else zero
    if empty[1]:
        return None if empty[0] else infinity
    return rounded(f, f.value(x) / f.value(y), sign)


def square_root(f, x):
    """`GMIR.FPFormat.root` for a pattern that is not a NaN."""
    if not x & ~f.signbit or x == f.top << f.frac:
        return x
    if f.sign(x):
        return None
    # The root in units of 2**-k. The last bit says that the root is not exact.
    k = f.bias + 2 * f.frac + 8
    scaled = f.value(x) * (1 << 2 * k)
    n = scaled.numerator // scaled.denominator
    r = isqrt(n)
    return rounded(f, Fraction(2 * r + (r * r != scaled), 1 << k + 1), 0)


class Choice:
    """The choice numbers of an operation with NaN results. `result(*xs)` is None for a NaN result."""

    def __call__(self, *args):
        *xs, n = args
        found = None if any(map(self.f.is_nan, xs)) else self.result(*xs)
        return nan_result(self.f, self.extra(xs), self.inputs(xs), n) if found is None else found

    def inputs(self, xs):
        return [(self.f.quiet(x), self.f.payload(x)) for x in xs if self.f.is_nan(x)]

    def extra(self, xs):
        return self.env.extra.get((self.key, *xs), ())

    def numbers(self, *xs):
        if not any(map(self.f.is_nan, xs)) and self.result(*xs) is not None:
            return (0,)
        every = [s for s in (0, 1)]
        every += [8 * k + 2 * case + s for s in (0, 1) for case in (1, 2) for k in range(len(self.inputs(xs)))]
        every += [8 * p + 6 + s for s in (0, 1) for p in self.extra(xs)]
        return tuple({self(*xs, n): n for n in reversed(every)}.values())


class Arith(Choice):
    """`GMIR.arithRun`."""

    def __init__(self, env, op, f):
        self.env, self.op, self.f = env, op, f
        self.key = f"{next(k for k, v in BINARY.items() if v == op)}:{f.name}"

    def result(self, x, y):
        return arithmetic(self.op, self.f, x, y)


class Root(Choice):
    """`GMIR.rootRun`."""

    def __init__(self, env, f):
        self.env, self.f, self.key = env, f, "G_FSQRT:" + f.name

    def result(self, x):
        return square_root(self.f, x)


class Fma(Choice):
    """`GMIR.fmaRun`."""

    def __init__(self, env, f):
        self.env, self.f, self.key = env, f, "G_FMA:" + f.name

    def result(self, x, y, z):
        return float_fused.fused(self.f, x, y, z, rounded)


class Fmad:
    """`GMIR.fmadRun`: G_FMUL with the low half of the choice, then G_FADD with the high half."""

    def __init__(self, env, f):
        self.f, self.mul, self.add = f, Arith(env, "mul", f), Arith(env, "add", f)

    def __call__(self, x, y, z, n):
        return self.add(self.mul(x, y, n % (1 << self.f.coins)), z, n >> self.f.coins)

    def numbers(self, x, y, z):
        every = [i | j << self.f.coins for i in self.mul.numbers(x, y) for j in self.add.numbers(self.mul(x, y, i), z)]
        return tuple({self(x, y, z, n): n for n in reversed(every)}.values())


class Extreme(Choice):
    """`GMIR.extremeRun`. The top bit of a choice selects the NaN if G_FMINNUM or G_FMAXNUM permits the number too."""

    def __init__(self, env, op, f):
        self.env, self.op, self.f, self.rule = env, op, f, float_fused.rule(op)

    def extra(self, xs):
        sets = [self.env.extra.get((f"{float_fused.OPCODES[op]}:{self.f.name}", *xs), ())
                for op in (self.op, float_fused.WIDER.get(self.op, self.op))]
        return tuple(p for p in sets[0] if p in sets[1])

    def inputs(self, xs):
        found = super().inputs(xs)
        return [(1, p) for _, p in found] if self.rule == float_fused.IEEE else found

    def __call__(self, x, y, n):
        f, high = self.f, n >> self.f.coins & 1
        nans = [v for v in (x, y) if f.is_nan(v)]
        if not nans:
            free = self.rule == float_fused.EITHER and self.env.zeros and not (x | y) & ~f.signbit and n & 1
            return float_fused.pick(f, float_fused.is_max(self.op) != bool(free), x, y)
        if len(nans) == 1:
            number, quiet = y if f.is_nan(x) else x, f.quiet(nans[0])
            if (self.rule == float_fused.NUMBER or self.rule == float_fused.IEEE and quiet
                    or self.rule == float_fused.EITHER and (quiet or not (self.env.signaling and high))):
                return number
        return nan_result(f, self.extra((x, y)), self.inputs((x, y)), n % (1 << f.coins))

    def numbers(self, x, y):
        every = [0, 1, *(8 * k + 2 * case + s for s in (0, 1) for case in (1, 2) for k in (0, 1))]
        every += [8 * p + 6 + s for s in (0, 1) for p in self.extra((x, y))]
        every += [n | 1 << self.f.coins for n in every]
        return tuple({self(x, y, n): n for n in reversed(every)}.values())


class Flip(NamedTuple):
    """`GMIR.flipRun`: an odd choice changes the sign of a zero."""
    f: Format

    def __call__(self, x, n):
        return x ^ self.f.signbit if n & 1 and not x & ~self.f.signbit else x

    def numbers(self, x):
        return (0, 1) if not x & ~self.f.signbit else (0,)


def compiled(inst, env):
    """`FPInst.compile`: `call`, `call2` and `call3` sites stand for `GMIR.fpSite`, `fpSite₂` and `fpSite₃`."""
    if not is_fp(inst):
        return inst
    if inst[0] == "fused":
        _, kind, f, dst, a, b, c, tmp = inst
        return ("call3", f.width, f.width, float_fused.fused_coins(f, kind), dst, a, b, c, tmp,
                Fma(env, f) if kind == "fma" else Fmad(env, f))
    if inst[0] == "extreme":
        _, op, f, dst, a, b, tmp = inst
        return "call2", f.width, f.width, float_fused.extreme_coins(f), dst, a, b, tmp, Extreme(env, op, f)
    if inst[0] == "arith":
        _, op, f, dst, a, b, tmp = inst
        return "call2", f.width, f.width, f.coins, dst, a, b, tmp, Arith(env, op, f)
    if inst[0] == "flip":
        _, f, dst, src, tmp = inst
        return "call", f.width, f.width, 1, dst, src, tmp, Flip(f)
    if inst[0] == "root":
        _, f, dst, src, tmp = inst
        return "call", f.width, f.width, f.coins, dst, src, tmp, Root(env, f)
    key, *modes = inst[:3] if inst[0].endswith("In") else (inst[0],)
    *formats, dst, src, tmp = inst[1 + len(modes):]
    a, b = formats[0], formats[-1]
    run = Cast(env, a, b, *modes) if key.startswith("cast") else Canon(env, a, *modes)
    return "call", a.width, b.width, b.coins, dst, src, tmp, run


def permitted(a, b, x, env=Env(), i=IEEE, o=IEEE):
    """Every result of a conversion of the pattern `x`."""
    run = Cast(env, a, b, i, o)
    return {run(x, n) for n in run.numbers(x)}


__all__ = ["FORMATS", "Env", "FPProgram", "Format", "constant", "environment", "format_of", "program_of", "projected"]
