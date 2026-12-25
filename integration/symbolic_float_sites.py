"""Guarded FPInst.alts. Guards depend only on entry bits and target coins.

A Pattern is SVal.bits. Each (identity, phase) pair denotes a fresh,
universally quantified bit XOR a Boolean function of the known bits.
"""
from float_format import BFLOAT, DOUBLE, SINGLE
import float_wide
import region_float
from symbolic_bits import bits, Unsupported
from symbolic_float_arith import align, arithmetic, cast, from_integer, nan, plus, root


class Pattern(tuple):
    # Even an all-constant .bits value takes a different transfer from
    # .known in FPInst.alts. Keep them distinct when joining paths.
    def __eq__(self, other):
        return isinstance(other, Pattern) and tuple.__eq__(self, other)

    __hash__ = tuple.__hash__


def free(w):
    return Pattern((object(), -1) for _ in range(w))


def quiet(f):
    return Pattern(free(f.frac-1) + (1,) * (f.width-f.frac) + free(1))


def flush(c, mode, f, x, enabled=1):
    if mode == "ieee":
        return x
    subnormal = c.both(-c.any(x[f.frac:-1]), c.any(x[:f.frac]))
    zero = bits(f.width-1, 0) + (x[-1] if mode == "preservesign" else -1,)
    return c.select(c.both(enabled, subnormal), zero, x)


def via_single(c, x, w, u, j):
    """Both viaSingle readings, with and without the final input flush."""
    r = cast(c, DOUBLE, SINGLE, x)
    narrow = flush(c, u, SINGLE, r, j)
    kept = c.equal(flush(c, w, SINGLE, narrow), r)
    again = cast(c, SINGLE, DOUBLE, r)
    moved = c.select(c.less(again[:-1], x[:-1]), plus(c, r, 1), plus(c, r, -1))
    odd = c.select(kept, c.select(c.either(r[0], c.equal(again, x)), r, moved), (1,) + narrow[1:])
    read = flush(c, w, SINGLE, odd)
    base = c.select(kept, cast(c, DOUBLE, BFLOAT, x), cast(c, SINGLE, BFLOAT, odd))
    return base, c.select(c.equal(read, odd), base, cast(c, SINGLE, BFLOAT, read))


def canonical(c, f, i, o, x, bit):
    """canonAt in FPOp.values order."""
    signed_i, signed_o = ("preservesign" if m == "positivezero" else m for m in (i, o))
    for enabled in (bit, 1):
        yield flush(c, o, f, flush(c, i, f, x), enabled)
        yield flush(c, signed_o, f, flush(c, signed_i, f, x), enabled)


def conversions(c, inst, x, coin):
    modes, a, b = region_float.parts(inst)
    if not modes:
        yield x if b is None else cast(c, a, b, x)
        return
    # FPOp.every unions both states of each output flush. A target
    # reading fixes those bits but does not choose the environment.
    low = (-1, 1) if coin is None else (coin[0],)
    if b is None:
        for bit in low:
            yield from canonical(c, a, *modes, x, bit)
        return
    i, w, u, o = modes
    read = flush(c, i, a, x)
    values = [cast(c, a, b, read)]
    if a == DOUBLE and b == BFLOAT:
        for j in ((-1, 1) if coin is None else (coin[1],)):
            values.extend(via_single(c, read, w, u, j))
    elif w != i:
        values.append(cast(c, a, b, flush(c, w, a, x)))
    for result in values:
        for bit in low:
            yield flush(c, o, b, result, bit)


def extremes(c, op, f, x, y, low, high):
    """FPExtreme.outcomes as guarded (invalid, number) pairs."""
    rule = float_wide.RULES[op]
    nx, ny = nan(c, f, x), nan(c, f, y)
    signal = c.either(c.both(nx, -x[f.frac-1]), c.both(ny, -y[f.frac-1]))
    less = c.mux(c.xor(x[-1], y[-1]), x[-1], c.xor(x[-1], c.less(x, y)))
    first = less if op.startswith("min") else -less
    pick = c.select(first, x, y)
    bad = c.either(nx, ny) if rule == "propagate" else c.both(nx, ny)
    if rule == "ieee":
        bad = c.either(bad, signal)
    yield 1, bad, c.select(nx, y, c.select(ny, x, pick))
    if rule == "num":
        yield c.both(high, signal), 1, pick
        yield c.both(low, -c.any(x[:-1] + y[:-1])), -1, c.select(first, y, x)


def integral(c, op, f, x):
    """Round a binary magnitude by the exponent. Carry into the exponent is intentional."""
    def up(nonzero, guard, sticky, odd):
        if op == "trunc":
            return -1
        if op in ("ceil", "floor"):
            return c.both(nonzero, x[-1] if op == "floor" else -x[-1])
        return guard if op == "round" else c.both(guard, c.either(sticky, odd))

    magnitude, exponent = x[:-1], x[f.frac:-1]
    half = bits(len(magnitude), (f.bias - 1) << f.frac)
    one = bits(len(magnitude), f.bias << f.frac)
    small = up(c.any(magnitude), -c.less(magnitude, half), c.less(half, magnitude), -1)
    value = c.select(c.less(magnitude, one), c.select(small, one, bits(len(magnitude), 0)), magnitude)
    for k in range(1, f.frac + 1):
        match = c.equal(exponent, bits(len(exponent), f.bias + f.frac - k))
        carry = up(c.any(x[:k]), x[k-1], c.any(x[:k-1]), 1 if k == f.frac else x[k])
        high = magnitude[k:]
        rounded = bits(k, 0) + c.select(carry, plus(c, high, 1), high)
        value = c.select(match, rounded, value)
    return value + x[-1:]


def selection(c, op, f, x, y, z):
    """Both ordered minimum chains of FPIntegral.median. All NaN payload bits are explicit."""
    def pick(a, b, high=False):
        less = c.mux(c.xor(a[-1], b[-1]), a[-1], c.xor(a[-1], c.less(a, b)))
        return c.select(-less if high else less, a, b)

    def minimum(a, b, priority):
        na, nb = nan(c, f, a), nan(c, f, b)
        qa = a[:f.frac-1] + (1,) + a[f.frac:]
        qb = b[:f.frac-1] + (1,) + b[f.frac:]
        r = c.select(na, c.select(nb, qa, b), c.select(nb, a, pick(a, b)))
        if priority:
            r = c.select(c.both(nb, -b[f.frac-1]), qb, r)
            r = c.select(c.both(na, -a[f.frac-1]), qa, r)
        return r

    if op == "clamp_true_true":
        zero = bits(f.width, 0)
        yield c.select(nan(c, f, x), zero, pick(pick(x, zero, True), bits(f.width, f.bias << f.frac)))
        return
    invalid = c.any(nan(c, f, v) for v in (x, y, z))
    middle = pick(pick(x, y), pick(pick(x, y, True), z), True)
    for priority in (True, False):
        yield c.select(invalid, minimum(minimum(x, y, priority), z, priority), middle)


def wide(c, inst, xs, coin):
    op, f, modes = float_wide.parts(inst)
    if op in float_wide.INTEGRAL.values():
        args = [flush(c, modes[0], f, x) for x in xs]
        if op in float_wide.ROUNDING.values():
            yield 1, nan(c, f, args[0]), integral(c, op, f, args[0])
        else:
            for r in selection(c, op, f, *args):
                yield 1, -1, flush(c, modes[1], f, r)
        return
    if modes and op in float_wide.COUNT:
        i, o = modes
        last = 1 if coin is None else coin[f.coins+1]
        xs = xs[:float_wide.COUNT[op]]
        for args in (xs, [flush(c, i, f, x) for x in xs]):
            if op == "read":
                bad, r = nan(c, f, args[0]), args[0]
            else:
                bad, r = root(c, f, *args) if op == "root" else arithmetic(c, f, op, *args)
            yield 1 if coin is None else c.either(-last, coin[f.coins]), bad, r
            yield last, bad, flush(c, o, f, r)
        return
    if op == "fma":
        yield 1, *arithmetic(c, f, op, *xs)
        if f == BFLOAT:
            invalid, r = arithmetic(c, SINGLE, op, *(bits(16, 0) + x for x in xs))
            yield 1, invalid, cast(c, SINGLE, f, r)
        return
    low, high, last = (1, 1, 1) if coin is None else (coin[0], coin[f.coins], coin[f.coins+1])
    yield from extremes(c, op, f, *xs[:2], low, high)
    if modes:
        i, o = modes
        read = [flush(c, i, f, x) for x in xs[:2]]
        for g, bad, r in extremes(c, op, f, *read, low, high):
            yield g, bad, r
            yield c.both(g, last), bad, flush(c, o, f, r)


def payloads(c, inst, xs):
    """FPWide.ins, FPFormat.nans and carry, before removing non-NaNs."""
    kinds = region_float.formats(inst)
    a, f = kinds[0], kinds[-1]
    ieee = False
    if float_wide.is_wide(inst):
        op = float_wide.parts(inst)[0]
        xs = xs[:float_wide.ARITY.get(op, 2)]
        ieee = float_wide.RULES.get(op) == "ieee"
    for x in xs:
        yield nan(c, a, x), 1 if ieee else x[a.frac-1], align(x[:a.frac-1], f.frac-1)


def nan_word(c, f, operands, coin):
    """nanResult for the fixed cases. The index counts only NaN operands."""
    index = coin[3:f.coins]
    count = bits(len(index), 0)
    payload, q = bits(f.frac-1, 0), 1
    for present, quiet_bit, carried in operands:
        here = c.both(present, c.equal(index, count))
        payload = c.select(here, carried, payload)
        q = c.mux(here, quiet_bit, q)
        count = c.select(present, plus(c, count, 1), count)
    keep = c.both(-coin[1], coin[2])
    q = c.any((-keep, q, -c.any(payload)))
    payload = c.select(c.xor(coin[1], coin[2]), payload, bits(f.frac-1, 0))
    return payload + (q,) + (1,) * (f.width-1-f.frac) + (coin[0],)


def nan_results(c, inst, xs, coin):
    f = region_float.formats(inst)[-1]
    if inst[0].startswith("canon"):
        yield 1, quiet(f)
        return
    operands = list(payloads(c, inst, xs))
    if coin is not None:
        extra = c.both(coin[1], coin[2])
        yield -extra, nan_word(c, f, operands, coin)
        yield extra, None if inst[0].startswith("cast") else quiet(f)
        return
    yield 1, quiet(f)
    for present, q, payload in operands:
        yield c.both(present, -q), Pattern(payload + (-1,) + (1,) * (f.width-1-f.frac) + free(1))


def patterned(c, inst, xs, coin):
    """plainAlts on bits, quietAlts and silentAlts."""
    a, *rest = region_float.formats(inst)
    f = rest[-1] if rest else a
    kind = inst[0]
    if kind in ("int", "wideIn"):
        yield 1, free(f.width)
        return

    def silent(x):
        if isinstance(x, Pattern):
            return c.all(-1 if isinstance(bit, tuple) else bit for bit in x[a.frac-1:-1])
        return c.either(-nan(c, a, x), x[a.frac-1])

    ok = c.all(silent(x) for x in xs)
    yield -ok, free(f.width)
    if kind == "wide" and inst[1] != "fma":
        numbers = [-1 if isinstance(x, Pattern) else -nan(c, f, x) for x in xs[:2]]
        both = c.all(numbers)
        yield c.both(ok, both), free(f.width)
        ok = c.both(ok, -both)
        if float_wide.RULES[inst[1]] != "propagate":
            for n, x in zip(numbers, xs):
                yield c.both(ok, n), x
            ok = c.both(ok, -c.any(numbers))
    if coin is not None and not kind.startswith("canon"):
        preferred = -c.any(coin[1:3])
        yield c.both(ok, preferred), bits(f.width-1, f.nan(0, 1, 0)) + (coin[0],)
        ok = c.both(ok, -preferred)
    yield ok, quiet(f)


def alternatives(c, inst, xs, coin):
    """One guarded union. None denotes SVal.unknown, never a concrete bit."""
    kind = inst[0]
    if None in xs or kind == "hole":
        yield 1, None if None in xs else xs[0]
        return
    f = region_float.formats(inst)[-1]
    x = xs[0]
    if kind == "flip":
        if isinstance(x, Pattern):
            ok = c.all(-1 if isinstance(b, tuple) else b for b in x[f.frac-1:-1])
            yield ok, x
            yield -ok, None
        else:
            sign = x[-1]
            if coin is None:
                yield 1, x
                yield -c.any(x[:-1]), x[:-1] + (-sign,)
            else:
                yield 1, x[:-1] + (c.xor(sign, c.both(coin[0], -c.any(x[:-1]))),)
        return
    if any(isinstance(v, Pattern) for v in xs):
        yield from patterned(c, inst, xs, coin)
        return
    if kind == "int":
        yield 1, from_integer(c, f, x, inst[1] == "G_SITOFP")
        return
    if region_float.is_conversion(inst):
        invalid = nan(c, region_float.formats(inst)[0], x)
        for r in dict.fromkeys(conversions(c, inst, x, coin)):
            yield -invalid, r
    else:
        if float_wide.is_wide(inst):
            outcomes = wide(c, inst, xs, coin)
        elif kind == "arith":
            outcomes = [(1, *arithmetic(c, f, inst[1], *xs))]
        elif kind == "root":
            outcomes = [(1, *root(c, f, x))]
        else:
            raise Unsupported(kind)
        invalid = -1
        for guard, bad, r in outcomes:
            invalid = c.either(invalid, c.both(guard, bad))
            yield c.both(guard, -bad), r
    if invalid != -1:
        for guard, word in nan_results(c, inst, xs, coin):
            yield c.both(invalid, guard), word
