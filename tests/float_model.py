"""An independent executor for the MIR pairs of float_cases.py and float_arith_cases.py (Phase 2.9, 29A01 to 29B09).

It reads MIR text and uses no reader, graph, format table or semantics of the product. The numeric results come from
float_reference.py, which rounds exact fractions. The NaN results are the text of LangRef.md at the model pin, "Behavior of
Floating-Point NaN values": the sign is free, and the rest is the preferred NaN, the quieted operand, the unchanged operand
or an extra payload of the target.

`Target` has the things that LangRef leaves to a target. A verdict must be correct for each target.
"""
from fractions import Fraction
import itertools
import random
import re
from typing import NamedTuple

import float_reference as ref

FORMATS = dict(f16=(16, 10), bf16=(16, 7), f32=(32, 23), f64=(64, 52))
WORDS = dict(half="f16", bfloat="bf16", float="f32", double="f64")


class Target(NamedTuple):
    extra: tuple = ()           # Extra quiet payloads of a conversion and of arithmetic.
    ordered: tuple = ()         # Extra quiet payloads of arithmetic if the first operand is the smaller pattern.
    canonical: int | None = None    # The fraction of the only canonical NaN, or None if the payload stays.


TARGETS = Target(), Target(extra=(1, 5)), Target(canonical=0), Target(ordered=(9,))
ARITHMETIC = {"G_FADD": ref.add, "G_FSUB": ref.sub, "G_FMUL": ref.mul, "G_FDIV": ref.div, "G_FSQRT": ref.sqrt}


def nan(fmt, x):
    w, m = FORMATS[fmt]
    top = (1 << w - 1 - m) - 1
    return x >> m & top == top and x % (1 << m) != 0


def both_signs(fmt, fraction):
    w, m = FORMATS[fmt]
    top = (1 << w - 1 - m) - 1
    return [s << w - 1 | top << m | fraction for s in (0, 1)]


def convert(src, dst, x, target):
    if not nan(src, x):
        return [ref.convert(src, dst, x)]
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
    if found != ref.NAN:
        return [found]
    quiet = 1 << FORMATS[fmt][1] - 1
    some = [quiet, *(quiet | p for p in target.extra), *(quiet | p for p in target.ordered if len(xs) > 1 and xs[0] < xs[1])]
    for x in xs:
        if nan(fmt, x):
            fraction = x % (1 << FORMATS[fmt][1])
            some += [fraction | quiet, fraction]
    return [y for f in dict.fromkeys(some) for y in both_signs(fmt, f)]


def canonicalize(fmt, x, target):
    if not nan(fmt, x):
        return [x]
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
        elif s and not s.startswith("successors"):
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


def outcomes(lines, entry, target):
    """The set of all observed results for one entry state."""
    blocks, found = parse(lines), set()
    names = observed(blocks)
    todo = [("bb.0", 0, dict(entry), {}, None)]
    while todo:
        here, k, regs, types, came = todo.pop()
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
        m = re.match(r"(%\w+):_\((\w+)\)", left)
        name, ty = (m[1], m[2]) if m else (left, None)
        op, *_ = code.split()
        args = re.findall(r"[%$]\w[\w.]*", code)
        if op == "G_PHI":
            values = [regs[args[args.index("%" + came) - 1]]]
        elif op == "G_CONSTANT":
            text = code.split()[-1]
            values = [int(text == "true") if text in ("true", "false") else int(text) % (1 << width(ty))]
        elif op == "G_FCONSTANT":
            values = [constant(*code.split()[1:])]
        else:
            x = regs[args[0]]
            src = types.get(args[0])
            if op in ("COPY", "G_BITCAST", "G_ZEXT"):
                values = [x]
            elif op == "G_ANYEXT":
                # Two values of the high bits. The two sides use the same ones, so a comparison of the sets is fair.
                values = [x, x | (1 << width(ty)) - (1 << width(src))]
            elif op == "G_TRUNC":
                values = [x % (1 << width(ty))]
            elif op in ("G_AND", "G_XOR", "G_OR"):
                values = [dict(G_AND=x & regs[args[1]], G_XOR=x ^ regs[args[1]], G_OR=x | regs[args[1]])[op]]
            elif op == "G_SEXT":
                values = [x | (1 << width(ty)) - (1 << width(src)) if x >> width(src) - 1 else x]
            elif op == "G_LSHR":
                values = [x >> regs[args[1]]]
            elif op == "G_ICMP":
                values = [int(x == regs[args[1]])]      # The cases have the predicate eq only.
            elif op == "G_SELECT":
                values = [regs[args[1 if x else 2]]]
            elif op == "G_UDIV":
                if not regs[args[1]]:
                    found.add("undefined")
                    continue
                values = [x // regs[args[1]]]
            elif op in ARITHMETIC:
                values = arithmetic(op, ty, [regs[a] for a in args], target)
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
        todo += [(here, k + 1, {**regs, name: v}, {**types, name: ty}, came) for v in values]
    return found


def entries(old):
    """Entry states with the boundary patterns of the formats of the function, and a branch condition of each value."""
    text = old if isinstance(old, str) else "\n".join(old)
    inputs = {name: 64 if "_" in name else 32 for name in re.findall(r"COPY (\$\w+)", text)}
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
    special = list(dict.fromkeys(special)) or [0, 1, 0xffffffff]
    if not inputs:
        return [{}]
    first, *others = sorted(inputs)
    # The other inputs also have the same value, the value with the other sign, and the next value of the list.
    return [{first: x % (1 << inputs[first]), **{o: y % (1 << inputs[o]) for o in others}} for x, after in zip(
        special, special[1:] + special[:1]) for y in (0, 1, 0xffffffff, x, x ^ 1 << inputs[first] - 1, after)[:6 if others else 1]]


def verdict(old, new):
    """PROVED if each result of the new side is a result of the old side on the tested states, for each target. REFUTED if a
    state of each target has another result. None if the targets differ."""
    answers = set()
    for target in TARGETS:
        answers.add(all(outcomes(new, e, target) <= outcomes(old, e, target) for e in entries(old)))
    return {(True,): "PROVED", (False,): "REFUTED"}.get(tuple(answers))
