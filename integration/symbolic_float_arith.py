"""FPFormat arithmetic on little-endian symbolic_bits words.

A normalized finite magnitude is m * 2^(e + 1 - len(m)). The high bit of
m is set unless m is zero. Signed exponents include the normalization
of subnormals and the full exponent range of an unrounded product.
"""
from symbolic_bits import bits, resize, Unsupported
from symbolic_ops import Value, class_bit, compare


def exponent(n):
    return bits(14, n)


def plus(c, x, n):
    return c.add(x, bits(len(x), n))[0]


def nan(c, f, x):
    return c.both(c.all(x[f.frac:-1]), c.any(x[:f.frac]))


def inf(c, f, x):
    return c.both(c.all(x[f.frac:-1]), -c.any(x[:f.frac]))


def classify(c, f, x):
    return class_bit(c, nan(c, f, x), inf(c, f, x), -c.any(x[:-1]),
                     -c.any(x[f.frac:-1]), x[-1], x[f.frac-1])


def align(x, width):
    """Keep the binary point at the most significant end."""
    return ((-1,) * width + x)[-width:]


def normalize(c, m, e):
    for k in reversed(range((len(m) - 1).bit_length())):
        n = 1 << k
        shift = -c.any(m[-n:])
        m = c.select(shift, bits(n, 0) + m[:-n], m)
        e = c.select(shift, plus(c, e, -n), e)
    return m, e


def unpack(c, f, x):
    field = x[f.frac:-1]
    normal = c.any(field)
    e = c.select(normal, resize(field, 14), exponent(1))
    return normalize(c, x[:f.frac] + (normal,), plus(c, e, -f.bias))


def jam(c, x, count):
    """Shift right, folding all discarded bits into the low bit."""
    for k, enabled in enumerate(count):
        n = 1 << k
        if n >= len(x):
            enabled = c.any(count[k:])
        shifted = (c.any(x[:n+1]),) + resize(x[n+1:], len(x)-1)
        x = c.select(enabled, shifted, x)
        if n >= len(x):
            break
    return x


def infinity(f, sign):
    return bits(f.width-1, f.top << f.frac) + (sign,)


def pack(c, f, sign, m, e):
    """FPFormat.round. Shift into the subnormal bin before the only rounding."""
    biased = plus(c, e, f.bias)
    small = compare(c, "slt", biased, exponent(1))
    distance = c.select(small, c.add(exponent(1), biased, True)[0], exponent(0))
    field = c.select(small, exponent(0), biased)
    if len(m) < f.frac + 3:
        m = align(m, f.frac + 3)
    m = jam(c, m, distance)
    tail, kept = m[:-f.frac-1], m[-f.frac-1:]
    up = c.both(tail[-1], c.either(kept[0], c.any(tail[:-1])))
    mag = kept[:-1] + field[:f.width-1-f.frac]
    mag = c.add(mag, resize((up,), len(mag)))[0]
    mag = c.select(-c.less(field, exponent(f.top)), infinity(f, sign)[:-1], mag)
    return c.select(c.any(m), mag, bits(f.width-1, 0)) + (sign,)


def cast(c, a, f, x):
    """castValue on numbers, including infinity."""
    return c.select(inf(c, a, x), infinity(f, x[-1]), pack(c, f, x[-1], *unpack(c, a, x)))


def from_integer(c, f, x, signed):
    neg = x[-1] if signed else -1
    mag = c.select(neg, c.negate(x), x)
    return pack(c, f, neg, *normalize(c, mag, exponent(len(x)-1)))


def to_integer(c, f, x, w, signed, sat):
    """Truncate the magnitude before testing the signed or unsigned bounds."""
    m, e = unpack(c, f, x)
    sign = x[-1]
    shift = plus(c, e, 1-len(m))
    width = max(len(m), w+1)
    m = resize(m, width)
    mag = c.select(shift[-1], c.shift(m, c.negate(shift), right=True), c.shift(m, shift))
    mag = c.select(e[-1], bits(width, 0), mag)
    lo, hi = (1 << (w-1), (1 << (w-1))-1) if signed else (0, (1 << w)-1)
    bound = c.select(sign, bits(width, lo), bits(width, hi))
    bad = c.any((c.all(x[f.frac:-1]), c.less(bound, mag),
                 c.both(c.any(m), -compare(c, "slt", e, exponent(w)))))
    result = c.select(sign, c.negate(mag), mag)[:w]
    if sat:
        endpoint = c.select(sign, bits(w, -lo), bits(w, hi))
        result = c.select(nan(c, f, x), bits(w, 0), c.select(bad, endpoint, result))
    return Value(result, -1 if sat else bad)


def total(c, f, s, a, t, b):
    """Align the smaller magnitude. Cancellation by more than one bit
    requires an exponent difference <= 1, in which case alignment is exact.
    """
    x, u = a
    y, v = b
    width = max(len(x), len(y)) + 3
    x, y = align(x, width), align(y, width)
    swap = c.all((c.any(y), c.any((-c.any(x), compare(c, "slt", u, v),
                                    c.both(c.equal(u, v), c.less(x, y))))))
    large = c.select(swap, y, x)
    small = c.select(swap, x, y)
    high, low = c.select(swap, v, u), c.select(swap, u, v)
    small = jam(c, small, c.add(high, low, True)[0])
    diff = c.xor(s, t)
    # Two's complement subtraction with a symbolic carry-in.
    carry = diff
    result = []
    for p, q in zip(large, small):
        d = c.xor(p, c.xor(diff, q))
        result.append(c.xor(d, carry))
        carry = c.mux(d, carry, p)
    result.append(c.both(-diff, carry))
    sign = c.both(c.mux(swap, t, s), c.either(-diff, c.any(result)))
    return pack(c, f, sign, *normalize(c, tuple(result), plus(c, high, 1)))


def product(c, a, b):
    x, u = a
    y, v = b
    w = len(x) + len(y)
    m = c.product(resize(x, w), resize(y, w))
    e = c.add(u, v)[0]
    return c.select(m[-1], m, (-1,) + m[:-1]), c.select(m[-1], plus(c, e, 1), e)


def quotient(c, a, b):
    """Restoring division with remainder, x/y in [1/2, 2) for nonzero operands."""
    x, u = a
    y, v = b
    w = len(x)
    rem, den = resize(x, w+1), resize(y, w+1)
    q = []
    for _ in range(w+2):
        reduced, borrow = c.add(rem, den, True)
        q.append(-borrow)
        rem = (-1,) + c.select(borrow, rem, reduced)[:-1]
    m = (c.any(rem), *reversed(q))
    e = c.add(u, v, True)[0]
    m = c.select(c.any(x), m, bits(len(m), 0))
    return c.select(m[-1], m, (-1,) + m[:-1]), c.select(m[-1], e, plus(c, e, -1))


def isqrt(c, x):
    """After each pair of bits, prefix = q*q + rem with 0 <= rem <= 2*q."""
    q, rem = (), ()
    for i in reversed(range(0, len(x), 2)):
        rem = x[i:i+2] + rem
        trial = resize((1, -1) + q, len(rem))
        reduced, borrow = c.add(rem, trial, True)
        q = (-borrow,) + q
        rem = c.select(borrow, rem, reduced)[:len(q)+1]
    return q, rem


def root(c, f, x):
    m, e = unpack(c, f, x)
    # Make the exponent even. Compute one extra root bit and a sticky remainder.
    rad = align(m, 2*(len(m)+1)-1) + (-1,)
    q, rem = isqrt(c, c.select(e[0], (-1,) + rad[:-1], rad))
    result = pack(c, f, -1, (c.any(rem),) + q, e[1:] + (e[-1],))
    invalid = c.either(nan(c, f, x), c.both(x[-1], c.any(x[:-1])))
    return invalid, c.select(c.either(inf(c, f, x), -c.any(x[:-1])), x, result)


def arithmetic(c, f, op, x, y, z=None):
    """arithExact or fused, as (NaN result, numeric bits)."""
    # FPFormat.arith_add_zero, arith_sub_zero, arith_mul_one and
    # arith_div_one. The NaN arm still uses the original operands.
    if (op == "add" and y == bits(f.width, f.signbit) or
            op == "sub" and y == bits(f.width, 0) or
            op in ("mul", "div") and y == bits(f.width, f.bias << f.frac)):
        return nan(c, f, x), x
    a, b = unpack(c, f, x), unpack(c, f, y)
    ix, iy = inf(c, f, x), inf(c, f, y)
    zx, zy = -c.any(x[:-1]), -c.any(y[:-1])
    s, t = x[-1], y[-1]
    invalid = c.either(nan(c, f, x), nan(c, f, y))
    if op in ("add", "sub"):
        t = -t if op == "sub" else t
        invalid = c.either(invalid, c.all((ix, iy, c.xor(s, t))))
        r = total(c, f, s, a, t, b)
        return invalid, c.select(ix, x, c.select(iy, infinity(f, t), r))
    sign = c.xor(s, t)
    if op == "div":
        invalid = c.any((invalid, c.both(ix, iy), c.both(zx, zy)))
        r = pack(c, f, sign, *quotient(c, a, b))
        r = c.select(iy, bits(f.width-1, 0) + (sign,), r)
        return invalid, c.select(c.either(ix, zy), infinity(f, sign), r)
    invalid = c.any((invalid, c.both(ix, zy), c.both(iy, zx)))
    infinite = c.either(ix, iy)
    p = product(c, a, b)
    if op == "mul":
        r = pack(c, f, sign, *p)
    elif op == "fma":
        iz = inf(c, f, z)
        invalid = c.any((invalid, nan(c, f, z), c.all((infinite, iz, c.xor(sign, z[-1])))))
        r = c.select(iz, z, total(c, f, sign, p, z[-1], unpack(c, f, z)))
    else:
        raise Unsupported(op)
    return invalid, c.select(infinite, infinity(f, sign), r)
