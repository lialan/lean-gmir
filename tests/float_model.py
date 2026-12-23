"""An independent executor for the MIR pairs of float_cases.py, mode_cases.py, float_arith_cases.py, float_wide_cases.py,
float_minmax_cases.py and convert_cases.py (Phase 2.9, batches A and B, and 29C01 to 29C07).

It reads MIR text and uses no reader, graph, format table or semantics of the product. The numeric results come from
float_reference.py, which rounds exact fractions. The NaN results are the text of LangRef.md at the model pin, "Behavior of
Floating-Point NaN values": the sign is free, and the rest is the preferred NaN, the quieted operand, the unchanged operand
or an extra payload of the target.

A conversion to an integer can give poison. Each operation of this file gives poison for a poison operand, except G_SELECT for
the operand that it does not select. A poison result of the old side permits each result of the new side. Each instruction that reads a register of IMPLICIT_DEF gives it a
value of its own, from a list that is the same for the two sides.

`Target` has the things that LangRef leaves to a target, the denormal modes, and one reading of each open point of
docs/phase29/forms.json. A verdict must be correct for each target and each reading.
"""
from fractions import Fraction
import itertools
import random
import re
from typing import NamedTuple

import float_reference as ref

FORMATS = dict(f16=(16, 10), bf16=(16, 7), f32=(32, 23), f64=(64, 52))
WORDS = dict(half="f16", bfloat="bf16", float="f32", double="f64")
POISON, LACK = "poison", "no value"


class Target(NamedTuple):
    extra: tuple = ()           # Extra quiet payloads of a conversion and of arithmetic.
    ordered: tuple = ()         # Extra quiet payloads of arithmetic if the first operand is the smaller pattern.
    canonical: int | None = None    # The fraction of the only canonical NaN, or None if the payload stays.
    base: tuple = ("ieee", "ieee")      # The output mode and the input mode of each format except f32.
    single: tuple = ("ieee", "ieee")    # The same for f32.
    widened: bool = False       # The conversions are the steps of LegalizerHelper.cpp (`read_mode`, `through_single`).
    mandated: bool = False      # G_FCANONICALIZE must flush its result.
    same_sign: bool = False     # G_FCANONICALIZE flushes to a zero of the same sign.
    stepped: bool = False       # With `widened`: the last G_FPTRUNC of `through_single` obeys the input mode of f32.
    fused: tuple = ()           # Extra quiet payloads of G_FMA only.
    zeros: bool = False         # G_FMINNUM and G_FMAXNUM can return each of two zeros with different signs.
    signaling: bool = False     # They can return a NaN for a signaling NaN and a number.
    doubled: bool = False       # G_FMA of bf16 is the one of f32 and G_FPTRUNC.
    obeyed: bool = False        # A minimum or maximum operation obeys the denormal modes.

    def modes(self, fmt):
        return self.single if fmt == "f32" else self.base


TARGETS = Target(), Target(extra=(1, 5)), Target(canonical=0), Target(ordered=(9,))
# For the functions with G_FMA or a minimum or maximum operation: each reading of the open points too.
WIDE_TARGETS = (*TARGETS, Target(fused=(9,)), *(Target(zeros=z, signaling=s, doubled=d) for z, s, d in itertools.product(
    (False, True), repeat=3) if z or s or d))
WIDE = re.compile(r"G_FMAD?\b|G_F(?:MIN|MAX)\w+")
ARITHMETIC = {"G_FADD": ref.add, "G_FSUB": ref.sub, "G_FMUL": ref.mul, "G_FDIV": ref.div, "G_FSQRT": ref.sqrt}


def targets(attribute, wide=False):
    """Each target and each reading in the environment `denormal_fpenv(attribute)`. LangRef.md: a missing input mode is the output
    mode, a missing `float:` part is the base part, and a missing base part is ieee|ieee."""
    if attribute is None:
        return list(WIDE_TARGETS if wide else TARGETS)
    parts = dict(p.rsplit(": ", 1) if ": " in p else ("base", p) for p in attribute.split(", "))
    pairs = {k: tuple((p.split("|") * 2)[:2]) for k, p in parts.items()}
    base = pairs.get("base", ("ieee", "ieee"))
    if wide:
        # No function of float_minmax_cases.py has a conversion or G_FCANONICALIZE.
        return [t._replace(base=base, single=pairs.get("float", base), obeyed=x) for t in WIDE_TARGETS for x in (False, True)]
    return [t._replace(base=base, single=pairs.get("float", base), widened=w, mandated=m, same_sign=s, stepped=e)
            for t in TARGETS for w, e in ((False, False), (True, False), (True, True)) for m in (False, True) for s in (False, True)]


def flush(mode, fmt, x):
    """A subnormal value becomes a zero. The mode gives its sign."""
    w, m = FORMATS[fmt]
    sign, magnitude = divmod(x, 1 << w - 1)
    if mode == "ieee" or not 0 < magnitude < 1 << m:
        return x
    return sign << w - 1 if mode == "preservesign" else 0


def nan(fmt, x):
    w, m = FORMATS[fmt]
    top = (1 << w - 1 - m) - 1
    return x >> m & top == top and x % (1 << m) != 0


def both_signs(fmt, fraction):
    w, m = FORMATS[fmt]
    top = (1 << w - 1 - m) - 1
    return [s << w - 1 | top << m | fraction for s in (0, 1)]


def read_mode(src, dst, target):
    """The mode for a subnormal operand. In the reading `widened`, LegalizerHelper.cpp gives it. lowerFPEXT_BF16 shifts the bits
    of the bf16 value, and only a result in f64 needs a conversion, from f32. lowerFPTRUNC_F32_TO_BF16 adds and shifts the bits.
    lowerFPTRUNC_F64_TO_F16 also has integer operations only."""
    if target.widened and (src, dst) in (("bf16", "f32"), ("f32", "bf16"), ("f64", "f16")):
        return "ieee"
    return target.modes("f32" if target.widened and src == "bf16" else src)[1]


def through_single(x, target, flushes):
    """lowerFPTRUNC_F64_TO_BF16, with each instruction of lowerRoundInexactToOdd and lowerFPTRUNC_F32_TO_BF16. An instruction of
    f64 has the base modes. `flushes` has one choice for each floating-point result: G_FPTRUNC to f32, G_FPEXT to f64, and
    G_FPTRUNC to bf16. No text says that two instructions make the same choice."""
    narrowed, extended, last = flushes

    def given(fmt, y):
        return flush(target.modes(fmt)[1], fmt, y)

    def made(fmt, y, choice):
        return flush(target.modes(fmt)[0], fmt, y) if choice else y
    magnitude = (1 << 63) - 1
    narrow = made("f32", ref.convert("f64", "f32", given("f64", x)), narrowed)
    again = made("f64", ref.convert("f32", "f64", given("f32", narrow)), extended)
    keep = ref.compare("f64", "ueq", given("f64", x), given("f64", again)) or narrow & 1
    down = ref.compare("f64", "ogt", given("f64", x & magnitude), given("f64", again & magnitude))
    odd = narrow if keep else (narrow + (1 if down else -1)) % (1 << 32)
    # The integer operations of lowerFPTRUNC_F32_TO_BF16 read the bits. LangRef.md states a zero for the operand of that G_FPTRUNC.
    odd = given("f32", odd) if target.stepped else odd
    return made("bf16", (odd + (odd >> 16 & 1) + 0x7fff) % (1 << 32) >> 16, last)


def convert(src, dst, x, target):
    if not nan(src, x) and target.widened and (src, dst) == ("f64", "bf16"):
        return list(dict.fromkeys(through_single(x, target, c) for c in itertools.product((False, True), repeat=3)))
    if not nan(src, x):
        y = ref.convert(src, dst, flush(read_mode(src, dst, target), src, x))
        return list(dict.fromkeys([y, flush(target.modes(dst)[0], dst, y)]))
    m, n = FORMATS[src][1], FORMATS[dst][1]
    fraction, quiet = x % (1 << m), 1 << n - 1
    moved = fraction << n - m if n >= m else fraction >> m - n
    some = [quiet, moved | quiet, *(quiet | p for p in target.extra)]
    if moved:   # A zero fraction is an infinity and no NaN.
        some.append(moved)
    return [y for f in dict.fromkeys(some) for y in both_signs(dst, f)]


def arithmetic(op, fmt, xs, target):
    """The result of one operation, or each permitted NaN."""
    found = ARITHMETIC[op](fmt, *xs)
    return [found] if found != ref.NAN else nans(fmt, xs, target)


def nans(fmt, xs, target):
    """Each permitted NaN result for the operands `xs`."""
    quiet = 1 << FORMATS[fmt][1] - 1
    some = [quiet, *(quiet | p for p in target.extra), *(quiet | p for p in target.ordered if len(xs) > 1 and xs[0] < xs[1])]
    for x in xs:
        if nan(fmt, x):
            fraction = x % (1 << FORMATS[fmt][1])
            some += [fraction | quiet, fraction]
    return [y for f in dict.fromkeys(some) for y in both_signs(fmt, f)]


def wide(op, fmt, xs, target):
    """The results of G_FMA, G_FMAD and the minimum and maximum operations, from the texts of GenericOpcodes.td and LangRef.md."""
    if op == "G_FMAD":
        return list(dict.fromkeys(y for p in arithmetic("G_FMUL", fmt, xs[:2], target) for y in arithmetic("G_FADD", fmt, [p, xs[2]], target)))
    if op == "G_FMA":
        if any(nan(fmt, x) for x in xs):
            found = ref.NAN
        elif fmt == "bf16" and target.doubled:
            found = ref.fma("f32", *(ref.convert("bf16", "f32", x) for x in xs))
            found = found if found == ref.NAN else ref.convert("f32", "bf16", found)
        else:
            found = ref.fma(fmt, *xs)
        return [found] if found != ref.NAN else nans(fmt, xs, target._replace(extra=target.extra + target.fused))
    if target.obeyed:
        # LangRef.md, "denormal_fpenv": a subnormal operand is a zero, and a subnormal result can become a zero.
        out, given = target.modes(fmt)
        found = wide(op, fmt, [flush(given, fmt, x) for x in xs], target._replace(obeyed=False))
        return list(dict.fromkeys([*found, *(flush(out, fmt, y) for y in found)]))
    minimum, kind = op.startswith("G_FMIN"), op.replace("MAX", "MIN").removeprefix("G_FMIN")
    bad, good = [x for x in xs if nan(fmt, x)], [x for x in xs if not nan(fmt, x)]
    if not bad:
        # The host compares the exact values, and the sign bit separates the two zeros.
        a, b = sorted(xs, key=lambda x: (ref.compare(fmt, "ogt", x, xs[0]) - ref.compare(fmt, "olt", x, xs[0]), not x >> FORMATS[fmt][0] - 1))
        zeros = target.zeros and kind == "NUM" and ref.compare(fmt, "oeq", a, b)
        return [a, b] if zeros else [a if minimum else b]
    signaling = any(not x >> FORMATS[fmt][1] - 1 & 1 for x in bad)
    some = nans(fmt, xs, target)
    if kind == "NUM_IEEE":
        # IEEE 754-2008, minNum: a signaling NaN gives a quiet NaN.
        some = [y for y in some if y >> FORMATS[fmt][1] - 1 & 1]
        return some if signaling or not good else good
    if not good or kind == "IMUM":
        return some
    return good + (some if kind == "NUM" and signaling and target.signaling else [])


def canonical_path(x, target):
    """G_FCANONICALIZE of the bf16 number `x` as the legalizer calculates it: G_FPEXT to f32, G_FCANONICALIZE of f32 and G_FPTRUNC
    to bf16. Each instruction has its own choice. A conversion has the text of LangRef.md or its own lowering."""
    steps = [target._replace(widened=w) for w in (False, True)]
    return {z for s in steps for y in convert("bf16", "f32", x, s) for m in canonicalize("f32", y, target) for t in steps
            for z in convert("f32", "bf16", m, t)}


def canonicalize(fmt, x, target):
    if not nan(fmt, x):
        if fmt == "bf16" and target.widened:
            return sorted(canonical_path(x, target))
        out, given = ("preservesign" if k == "positivezero" and target.same_sign else k for k in target.modes(fmt))
        y = flush(given, fmt, x)
        return list(dict.fromkeys(([] if target.mandated else [y]) + [flush(out, fmt, y)]))
    m = FORMATS[fmt][1]
    if target.canonical is not None:
        return [both_signs(fmt, 1 << m - 1 | target.canonical)[0]]
    return both_signs(fmt, x % (1 << m) | 1 << m - 1)


def constant(word, text):
    """The two spellings of float_cases.py: `f0x` with the bits, and a decimal number with an exact value."""
    fmt = WORDS[word]
    return int(text[3:], 16) if text.startswith("f0x") else ref.encode(fmt, Fraction(text.lstrip("-")), text.startswith("-"))


def parse(lines):
    blocks, here = {"bb.0": []}, "bb.0"
    for s in lines.splitlines() if isinstance(lines, str) else lines:
        s = s.strip()
        if m := re.fullmatch(r"(bb\.\d+):", s):
            here = m[1]
            blocks.setdefault(here, [])
        elif s and not s.startswith(("successors", "liveins")):
            blocks[here].append(s)
    return blocks


def observed(blocks):
    """The registers that the last instructions copy, or that the end of the program names."""
    last = blocks[list(blocks)[-1]]
    if last[-1].startswith("S_ENDPGM"):
        return re.findall(r"implicit (\$\w+)", last[-1])
    copies = itertools.takewhile(lambda s: s.startswith("$"), reversed(last))
    return sorted(s.split(" = ")[0] for s in copies)


def width(ty):
    return int(re.sub(r"\D*", "", ty, count=1))


def signed(x, w):
    return x - (1 << w) if x >> w - 1 else x


def integral(code, op, ty, src, values):
    """The result of an operation with an integer result, or of a conversion from an integer. None for another operation."""
    x, w, v = values[0], width(ty), width(src) if src else None
    if m := re.fullmatch("G_([SU])ITOFP", op):
        return ref.from_int(m[1] == "S", v, ty, x)
    if m := re.fullmatch("G_FPTO([SU])I(_SAT)?", op):
        found = ref.to_int(m[1] == "S", w, src, x, bool(m[2]))
        return POISON if found is None else found
    if op == "G_SEXT":
        return signed(x, v) % (1 << w)
    if op == "G_ICMP":
        y = values[1]
        return int(dict(eq=x == y, ne=x != y, ult=x < y, ule=x <= y, slt=signed(x, v) < signed(y, v))[re.search(r"\((\w+)\)", code)[1]])
    if op in ("G_LSHR", "G_ADD", "G_OR"):
        y = values[1]
        return (x >> y if y < w else POISON) if op == "G_LSHR" else (x + y) % (1 << w) if op == "G_ADD" else x | y
    return None


def outcomes(lines, entry, target):
    """The set of all observed results for one entry state."""
    blocks, found = parse(lines), set()
    names = observed(blocks)
    todo = [("bb.0", 0, dict(entry), {}, None)]
    while todo:
        here, k, regs, types, came, *own = todo.pop()
        after = regs        # The registers for the next instruction. Only this instruction reads the values `own`.
        regs = {**regs, **own[0]} if own else regs
        if k == len(blocks[here]) or blocks[here][k].startswith("S_ENDPGM"):
            found.add(tuple(regs[n] for n in names))
            continue
        s = blocks[here][k]
        if s.startswith("G_BRCOND"):
            flag, to = re.findall(r"%[\w.]+", s)
            todo.append((to[1:], 0, regs, types, here) if regs[flag] else (here, k + 1, regs, types, came))
            continue
        if s.startswith("G_BR "):
            todo.append((s.split("%")[1], 0, regs, types, here))
            continue
        left, code = s.split(" = ", 1)
        m = re.match(r"(%\w+):\w+\((\w+)\)", left)
        name, ty = (m[1], m[2]) if m else (left, None)
        nneg, code = code.startswith("nneg "), code.removeprefix("nneg ")
        op, *_ = code.split()
        args = re.findall(r"[%$]\w[\w.]*", code)
        if lacking := [a for a in dict.fromkeys(args) if regs.get(a) == LACK]:
            # Zero, 1, -1, 2 and a quiet NaN of f32.
            some = itertools.product((0, 0x3f800000, 0xbf800000, 0x40000000, 0x7fc00001), repeat=len(lacking))
            todo += [(here, k, after, types, came, dict(zip(lacking, row))) for row in some]
            continue
        if op == "IMPLICIT_DEF":
            values = [LACK]
        elif op == "G_PHI":
            values = [regs[args[args.index("%" + came) - 1]]]
        elif op == "G_CONSTANT":
            text = code.split()[-1]
            values = [int(text == "true") if text in ("true", "false") else int(text) % (1 << width(ty))]
        elif op == "G_FCONSTANT":
            values = [constant(*code.split()[1:])]
        else:
            x = regs[args[0]]
            src = types.get(args[0])
            known = [regs[a] for a in args if a in regs]
            if op == "G_UDIV" and known[1] in (0, POISON):
                found.add("undefined")
                continue
            if op == "G_SELECT" and x != POISON:
                values = [known[1 if x else 2]]
            elif POISON in known:
                values = [POISON]
            elif (one := integral(code, op, ty, src, known) if ty else None) is not None:
                # LangRef.md, `nneg` of uitofp: a negative operand gives poison.
                values = [POISON if nneg and signed(x, width(src)) < 0 else one]
            elif op in ("COPY", "G_BITCAST", "G_ZEXT"):
                values = [x]
            elif op == "G_ANYEXT":
                # Two values of the high bits. The two sides use the same ones, so a comparison of the sets is fair.
                values = [x, x | (1 << width(ty)) - (1 << width(src))]
            elif op == "G_TRUNC":
                values = [x % (1 << width(ty))]
            elif op in ("G_AND", "G_XOR"):
                values = [x & regs[args[1]] if op == "G_AND" else x ^ regs[args[1]]]
            elif op == "G_UDIV":
                values = [x // regs[args[1]]]
            elif op in ARITHMETIC:
                values = arithmetic(op, ty, [regs[a] for a in args], target)
            elif WIDE.fullmatch(op):
                values = wide(op, ty, [regs[a] for a in args], target)
            elif op == "G_FCMP":
                values = [int(ref.compare(src, re.search(r"floatpred\((\w+)\)", code)[1], x, regs[args[1]]))]
            elif op == "G_IS_FPCLASS":
                values = [int(code.split(", ")[1]) >> ref.class_bit(src, x) & 1]
            elif op == "G_FCOPYSIGN":
                sign = 1 << width(ty) - 1
                values = [x & sign - 1 | (sign if regs[args[1]] >> width(types[args[1]]) - 1 else 0)]
            elif op in ("G_FNEG", "G_FABS"):
                sign = 1 << FORMATS[ty][0] - 1
                values = [x ^ sign if op == "G_FNEG" else x & sign - 1]
            elif op == "G_FCANONICALIZE":
                values = canonicalize(ty, x, target)
            elif op in ("G_FPEXT", "G_FPTRUNC"):
                values = convert(src, ty, x, target)
            else:
                raise ValueError(s)
        todo += [(here, k + 1, {**after, name: v}, {**types, name: ty}, came) for v in values]
    return found


def entries(old):
    """Entry states with the boundary patterns of the formats of the function, and a branch condition of each value."""
    text = old if isinstance(old, str) else "\n".join(old)
    # A read of a register that is no live-in has no value here, so `outcomes` fails.
    inputs = {name: 64 if "_" in name else 32 for line in re.findall("liveins: (.*)", text) for name in line.split(", ")}
    special = []
    for fmt in (f for f in FORMATS if re.search(rf"\({f}\)", text)):
        w, m = FORMATS[fmt]
        top = (1 << w - 1 - m) - 1
        magnitudes = [0, 1, (1 << m) - 1, 1 << m, (top << m) - 1, top << m, top << m | 1, top << m | 1 << m - 1,
                      top << m | 1 << m - 1 | 1, top << m | (1 << m) - 1, 0x3c01, 0x7c01, 0x7e01]
        special += [s << w - 1 | x for x in magnitudes for s in (0, 1)]
        # Numbers with many significand bits, for the rounding of an operation.
        rng = random.Random(1)
        special += [rng.getrandbits(m) | (top // 2 + k % 3 - 1) << m for k in range(16)]
    if re.search("G_FPTO|G_.ITOFP|G_FPTRUNC", text):
        # The points between two results, the limits of the integer types, and the first integers without an exact value.
        near = [Fraction(n, 4) for n in (7, 2, 510, 514, 1023, 1200, 800)]
        near += [1 + Fraction(1, 1 << k) + d for k in (8, 11, 24) for d in (0, Fraction(1, 1 << 25), Fraction(1, 1 << 29))]
        near += [Fraction((1 << k) - 1) for k in (7, 8, 15, 16, 31, 32, 63, 64)]
        special += [ref.encode(fmt, s * x) for fmt in FORMATS if re.search(rf"\({fmt}\)", text) for x in near for s in (1, -1)]
        special += [0x1010001, 0x1002001]       # Above the point between two bf16 or f16 values, by less than f32 has.
        special += [s * n % (1 << 64) for k in (3, 7, 8, 11, 15, 24, 25, 31, 53, 63) for n in ((1 << k), (1 << k) + 1, (1 << k) + 3)
                    for s in (1, -1)]
    special = list(dict.fromkeys(special)) or [0, 1, 0xffffffff]
    if not inputs:
        return [{}]
    triples = []
    if len(inputs) == 3 and "G_FMA" in text:
        # `(1 + u) * (1 - v) - 1` for small u and v: the rounding of the product shows. Also a NaN next to numbers.
        for fmt in (f for f in FORMATS if re.search(rf"\({f}\)", text)):
            w, m = FORMATS[fmt]
            top = (1 << w - 1 - m) - 1
            x, sign, inf = top // 2 << m, 1 << w - 1, top << m
            triples += [(x + 1, x - 2, x | sign), (x + 1, x + 1, x + 2 | sign), (inf | 1, x, x), (x, inf | 5, x), (x, x, inf | 1), (inf, 0, x),
                        (inf, x, inf | sign), (x, 0, sign), (x | sign, 0, sign)]
    first, *others = sorted(inputs)
    # The other inputs also have the same value, the value with the other sign, and the next value of the list.
    return [dict(zip(sorted(inputs), row)) for row in triples] + [{first: x % (1 << inputs[first]), **{o: y % (1 << inputs[o]) for o in others}} for x, after in zip(
        special, special[1:] + special[:1]) for y in (0, 1, 0xffffffff, x, x ^ 1 << inputs[first] - 1, after)[:6 if others else 1]]


def permits(old, new):
    """Each result of the new side is a result of the old side. Poison of the old side is each value, and undefined behavior of
    the old side is each result."""
    return "undefined" in old or "undefined" not in new and all(
        any(all(a in (POISON, b) for a, b in zip(x, y, strict=True)) for x in old) for y in new)


def answers(old, new, attribute=None):
    """For each target: each result of the new side is a result of the old side on the tested states."""
    text = "\n".join(s if isinstance(s, str) else "\n".join(s) for s in (old, new))
    return {target: all(permits(outcomes(old, e, target), outcomes(new, e, target)) for e in entries(old))
            for target in targets(attribute, bool(WIDE.search(text)))}


def verdict(old, new, attribute=None):
    """PROVED if `answers` is true for each target. REFUTED if a state of each target has another result. None if the targets differ."""
    return {(True,): "PROVED", (False,): "REFUTED"}.get(tuple(set(answers(old, new, attribute).values())))


def depends(old, new, field, attribute=None):
    """Two targets that differ only in `field` give different answers."""
    found = answers(old, new, attribute)
    return any(x != y for s, x in found.items() for t, y in found.items() if s != t and s._replace(**{field: getattr(t, field)}) == t)
