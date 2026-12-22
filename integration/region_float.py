"""Floating-point formats, constants and NaN choices: import, Lean text, echo and execution.

`FPProgram` extends `region_choice.ChoiceProgram` with the sites of GMIR/FPProgram.lean:

    ("cast", a, b, dst, src, tmp)     G_FPEXT or G_FPTRUNC from format a to format b
    ("canon", f, dst, src, tmp)       G_FCANONICALIZE

`tmp` is a register that MIR does not have. It holds the choice number. The sign operations, the
constants and G_BITCAST are bit operations: they have the instructions of region_program.py.

Rules of this module:

* The low-level type of a register identifies the format. `f16` and `bf16` are different. `s16` and
  `i16` identify no format, so an FP operation on them has no meaning here (29A02). Exactly one
  format of this model has 32 bits, and one has 64 bits, so `s32` and `s64` are sufficient there.
* A constant is read as text, with integers. No value goes through a host float (A1).
* A conversion or G_FCANONICALIZE needs a function whose IR shows the default environment. A denormal
  mode, `strictfp` or a missing IR function is a gap. Bit operations need no environment.
* An instruction flag on an FP operation is a gap.

Production path: `projected` rewrites the graph of one function. Generation and strict replay both
call it, in `region_replay.project`. The sign operations, G_FCONSTANT and G_BITCAST become integer
instructions, so a function without another FP operation gets a normal function verdict. The claim
about that `Program` is the claim of GMIR/FPProgram.lean (`fpProgram_det`).

WAITS FOR 2.6 C2: production proof, refutation and strict replay for programs with choices. A
conversion or G_FCANONICALIZE stays an unmodeled operation there, and it blocks each function
verdict. WAITS FOR 2.9 A3: other denormal modes, and f64 to bf16. WAITS FOR 2.9 C2:
flags. WAITS FOR 2.9 D1: vectors.

Semantic sources: see GMIR/FPSemantics.lean and docs/phase29/formats.md.
"""
from fractions import Fraction
import re
from typing import NamedTuple

from mir import Invalid
# region_graph puts region_core on the path, so it comes before region_choice.
from region_graph import check_operands, flags_of, integer, opcode_table, read_functions
from region_graph import graph_of as integer_graph
import region_choice
import region_vector
from region_choice import UNDEF, ChoiceProgram, lean_site
from region_program import Program, Unsupported, echo_inst, echo_term, lean_list, lean_term, width
from target import Unknown, describe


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

ARITHMETIC = ("G_FPEXT", "G_FPTRUNC", "G_FCANONICALIZE")
OPERATIONS = (*ARITHMETIC, "G_FNEG", "G_FABS", "G_FCONSTANT", "G_BITCAST")
# These operations move or resize bits. They have the same meaning for a register with an FP type.
TRANSPARENT = ("COPY", "G_TRUNC", "G_ZEXT", "G_ANYEXT", "G_IMPLICIT_DEF", "IMPLICIT_DEF", "G_FREEZE", "G_SELECT", "phi")
# Function attributes that give a permission or change a mode, unless they have the default value.
FREE_ATTRIBUTES = ("no-nans-fp-math", "no-infs-fp-math", "no-signed-zeros-fp-math", "unsafe-fp-math",
                   "approx-func-fp-math", "amdgpu-ieee")
MODES = ("ieee", "dx10-clamp", "fp32-input-denormals", "fp32-output-denormals", "fp64-fp16-input-denormals",
         "fp64-fp16-output-denormals")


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


def environment(text, name):
    """None if the snapshot shows the default FP environment of the function, else the gap.

    Two sources must agree. The IR attributes can state a dynamic mode, and `machineFunctionInfo`
    cannot. A test can change only the second. A printed dump has no IR function, so its
    environment is not known, and there is no default for that.
    """
    try:
        functions = describe(text)["functions"]
    except Unknown as exc:
        return f"fp-environment-unknown: {exc}"
    if name not in functions:
        return "fp-environment-unknown: no IR definition of the function"
    words = functions[name]["header"].split()
    for k, w in enumerate(words):
        key = w.strip('"')
        if "denormal" in key or key == "strictfp":
            return "fp-environment: " + key
        if key in FREE_ATTRIBUTES and words[k + 1:k + 3] != ["=", '"' + ("true" if key == "amdgpu-ieee" else "false") + '"']:
            return "fp-environment: " + key
    properties = read_functions(text)[name].get("properties")
    info = properties.get("machineFunctionInfo", {}) if isinstance(properties, dict) else None
    mode = info.get("mode", {}) if isinstance(info, dict) else None
    if not isinstance(mode, dict) or not mode.keys() <= set(MODES):
        return "fp-environment-unknown: machineFunctionInfo"
    changed = [k for k in MODES if k != "dx10-clamp" and str(mode.get(k, "true")) != "true"]
    return "fp-environment: " + changed[0] if changed else None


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


def imported(graph):
    """The graph with integer types, and (operation, formats, constant) for each FP instruction."""
    found, instrs, views = {}, [], {}
    for ins in graph["instrs"]:
        key, *extra = ins["opKey"].split(" ")
        reads, name = ins["reads"], ins["id"]
        types = [*ins["defs"], *(r["type"] for r in reads), *(w["value"]["type"] for w in ins["writes"])]
        for place, ty in [(r.get("loc"), r["type"]) for r in reads] + [
                (w["location"], w["value"]["type"]) for w in ins["writes"]]:
            if place:
                views.setdefault(place, set()).add(bits(ty))
        new = erased(ins)
        if key in OPERATIONS:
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
        elif any(t in FORMATS for t in types) or any(
                m[2] in FORMATS for m in map(UNDEF.fullmatch, extra) if m):
            if key not in TRANSPARENT or ins["flags"]:
                raise Unsupported("fp-operand: " + key)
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
    return dict(whole, instrs=instrs, unknowns=unknowns), found


def lowered(ins, op, formats, value):
    """The integer instruction with the meaning of a bit operation. `ins` has integer types.

    `neg_xor`, `abs_and` and `sign_masks` in GMIR/FPProgram.lean state the meaning.
    """
    ty, = ins["defs"]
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
    return ins["opKey"].split(" ")[0] in OPERATIONS or any(t in FORMATS for t in types)


def projected(doc):
    """The graph of the production path. A graph with an FP form that this module cannot read is unchanged.

    A conversion and G_FCANONICALIZE keep the effect `unmodeled-opcode`. Their keys name the formats,
    because the types do not.
    """
    if not any(map(has_float, doc["instrs"])):
        return doc
    try:
        whole, found = imported(doc)
    except (Unsupported, Invalid):
        return doc
    instrs = []
    for old, ins in zip(doc["instrs"], whole["instrs"], strict=True):
        op, formats, value = found.get(ins["id"], (None, (), None))
        if op in ARITHMETIC:
            ins = dict(ins, opKey=":".join([op, *(f.name for f in formats)]), valueIdentity="unique",
                       effects=dict(old["effects"], unknowns=["unmodeled-opcode"]))
        elif op:
            ins = lowered(ins, op, formats, value)
        instrs.append(ins)
    return dict(whole, instrs=instrs)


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
    if extra or len(types) != 1:
        raise Unsupported("unmodeled-opcode")
    if key == "G_BITCAST":
        if not all(integer(bits(t)) for t in (out, types[0])) or bits(out) != bits(types[0]):
            raise Unsupported("unmodeled-type")
        # MachineVerifier.cpp: "bitcast must change the type".
        if out == types[0] and (len(printed) != 2 or printed[0] == printed[1]):
            raise Unsupported("fp-bitcast: the type does not change")
        return key, (), None
    # The operand is first: `<2 x s16>` has no format, and that is a stronger reason than its shape.
    a, b = format_of(types[0]), format_of(out)
    if key in ("G_FNEG", "G_FABS", "G_FCANONICALIZE"):
        if a != b:
            raise Unsupported("fp-format-mismatch: " + key)
        return key, (a,), None
    if not (a.width < b.width if key == "G_FPEXT" else a.width > b.width):
        raise Unsupported("operand-type")
    if (a, b) == (DOUBLE, BFLOAT):
        raise Unsupported("fp-conversion: f64 to bf16")  # WAITS FOR 2.9 A3
    return key, (a, b), None


class FPProgram(ChoiceProgram):
    """One side as `GMIR.FPProgram`. `gap` is the result of `environment`."""

    def __init__(self, graph, gap="fp-environment-unknown: no snapshot", names=None, order=None):
        graph, self.floating = imported(graph)
        if gap and any(op in ARITHMETIC for op, *_ in self.floating.values()):
            raise Unsupported(gap)
        super().__init__(graph, names, order)

    def instructions(self, ins):
        if ins["id"] not in self.floating:
            return super().instructions(ins)
        op, formats, value = self.floating[ins["id"]]
        sites, reads = self.uses(ins["id"], ins["reads"])
        if op not in ARITHMETIC:
            return [*sites, Program.instruction(self, lowered(dict(ins, reads=reads), op, formats, value))]
        dst, atom = self.names[ins["id"] + "#0"], self.atom(reads[0])
        if atom[0] != "in":
            raise Unsupported("unmodeled-opcode")
        tmp = self.fresh(ins["id"] + "!nan", formats[-1].coins)
        if op == "G_FCANONICALIZE":
            return [*sites, ("canon", *formats, dst, atom[1], tmp)]
        return [*sites, ("cast", *formats, dst, atom[1], tmp)]

    def echo(self):
        """The value that `FPProgram.json` prints."""
        return dict(schema="LeanFPProgram/v1", blocks=[
            dict(insts=[echo_site(i) for i in insts], term=echo_term(term)) for insts, term in self.blocks])

    def lean(self):
        blocks = [f"⟨{lean_list(map(lean_fp, insts))}, {lean_term(term)}⟩" for insts, term in self.blocks]
        return f"⟨{lean_list(blocks)}, by decide +kernel⟩"

    def at(self, env):
        """`FPProgram.at`: the program that region_choice.py can execute."""
        return Compiled([([compiled(i, env) for i in insts], term) for insts, term in self.blocks])


class Compiled(NamedTuple):
    blocks: list


def is_fp(inst):
    return inst[0] in ("cast", "canon")


def echo_site(inst):
    if is_fp(inst):
        return [x.name if isinstance(x, Format) else x for x in inst]
    return list(inst) if region_choice.is_site(inst) else echo_inst(inst)


def lean_fp(inst):
    if is_fp(inst):
        return "." + " ".join(x.lean if isinstance(x, Format) else str(x) for x in inst)
    return f".base ({lean_site(inst)})"


def graph_of(text, name, side):
    return integer_graph(text, name, side).doc


def program_of(text, name, side="old"):
    """One side of a claim from raw snapshot text. The environment comes from the same text."""
    if not flags_of(read_functions(text)[name])["isSSA"]:
        raise Unsupported("expected SSA machine code")
    return FPProgram(graph_of(text, name, side), environment(text, name))


# Execution. The results are untrusted: tests and searches use them, a proof never does.


class Env(NamedTuple):
    """`GMIR.FPEnv` with finite tables: (operation key, operand) to its extra payloads, and the name of a
    format to the (sign, payload) of its only canonical NaN."""
    extra: dict = {}
    canonical: dict = {}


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
    """`GMIR.castRun`, and choice numbers that give each result once."""
    env: Env
    a: Format
    b: Format

    def __call__(self, x, n):
        if not self.a.is_nan(x):
            return cast_value(self.a, self.b, x)
        return nan_result(self.b, self.extra(x), [(self.a.quiet(x), carried(self.a, self.b, self.a.payload(x)))], n)

    def extra(self, x):
        return self.env.extra.get((cast_key(self.a, self.b), x), ())

    def numbers(self, x):
        if not self.a.is_nan(x):
            return (0,)
        every = [2 * case + s for s in (0, 1) for case in (0, 1, 2)]
        every += [8 * p + 6 + s for s in (0, 1) for p in self.extra(x)]
        return tuple({self(x, n): n for n in reversed(every)}.values())


class Canon(NamedTuple):
    """`GMIR.canonRun`."""
    env: Env
    f: Format

    def __call__(self, x, n):
        if not self.f.is_nan(x):
            return x
        if self.f.name in self.env.canonical:
            # One constant of the target: the choice has no effect.
            s, p = self.env.canonical[self.f.name]
            return self.f.nan(s & 1, 1, self.f.payload(p))
        return self.f.nan(n & 1, 1, self.f.payload(x))

    def numbers(self, x):
        return (0, 1) if self.f.is_nan(x) and self.f.name not in self.env.canonical else (0,)


def compiled(inst, env):
    """`FPInst.compile`: a `call` site stands for `GMIR.fpSite`."""
    if inst[0] == "cast":
        _, a, b, dst, src, tmp = inst
        return "call", a.width, b.width, b.coins, dst, src, tmp, Cast(env, a, b)
    if inst[0] == "canon":
        _, f, dst, src, tmp = inst
        return "call", f.width, f.width, f.coins, dst, src, tmp, Canon(env, f)
    return inst


def permitted(a, b, x, env=Env()):
    """Every result of a conversion of the pattern `x`."""
    site = Cast(env, a, b)
    return {site(x, n) for n in site.numbers(x)}


__all__ = ["FORMATS", "Env", "FPProgram", "Format", "constant", "environment", "format_of", "program_of", "projected"]
