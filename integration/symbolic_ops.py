"""The scalar Expr nodes shared by region_program.tree_of and rewrite DAGs."""
from typing import NamedTuple

import fixed_point
import float_ops
import region_convert
from families.fields import packed_result
from float_format import HALF, SINGLE, DOUBLE
from symbolic_bits import Unsupported, bits, resize

BY_WIDTH = {f.width: f for f in (HALF, SINGLE, DOUBLE)}


class Value(NamedTuple):
    word: tuple
    poison: int = -1


def choose(c, cond, yes, no):
    return Value(c.select(cond, yes.word, no.word), c.mux(cond, yes.poison, no.poison))


def mismatch(c, old, new):
    return c.both(-old.poison, c.either(new.poison, -c.equal(old.word, new.word)))


def compare(c, pred, x, y):
    if pred in ("eq", "ne"):
        eq = c.equal(x, y)
        return eq if pred == "eq" else -eq
    if pred[0] == "s":
        x, y = x[:-1] + (-x[-1],), y[:-1] + (-y[-1],)
    if pred[1:] in ("gt", "le"):
        x, y = y, x
    lt = c.less(x, y)
    return -lt if pred.endswith("e") else lt


def class_bit(c, nan, infinite, zero, small, negative, quiet):
    """FPBits.classBit as the ten LLVM FPClassTest bits."""
    def signed(neg, pos):
        return c.select(negative, bits(10, neg), bits(10, pos))

    finite = c.select(zero, signed(32, 64), c.select(small, signed(16, 128), signed(8, 256)))
    return c.select(nan, c.select(quiet, bits(10, 2), bits(10, 1)),
                    c.select(infinite, signed(4, 512), finite))


def classes(c, x):
    w = len(x)
    f = float_ops.FRACTION[w]
    mag = x[:-1]
    inf = bits(w - 1, (1 << (w - 1)) - (1 << f))
    return class_bit(c, c.less(inf, mag), c.equal(mag, inf), -c.any(mag),
                     -c.any(mag[f:]), x[-1], x[f-1])


def order_bit(c, nan, same, zeros, sx, sy, lt):
    """FPBits.orderBit in EQ, GT, LT, UNORDERED order."""
    less = c.mux(c.xor(sx, sy), sx, c.xor(lt, sx))
    return c.select(nan, bits(4, 8), c.select(c.either(same, zeros), bits(4, 1),
                    c.select(less, bits(4, 4), bits(4, 2))))


def matches_mask(c, word, mask):
    return c.any(b for i, b in enumerate(word) if mask >> i & 1)


def overflow(c, op, x, y, signed, incoming=-1):
    w = len(x)
    if op == "MUL":
        product = c.product(resize(x, 2*w, signed), resize(y, 2*w, signed))
        low = product[:w]
        return low, -c.equal(product, resize(low, 2*w, signed))
    sub = op == "SUB"
    result, carry = c.add(x, y, sub, incoming)
    if signed:
        same = c.xor(x[-1], y[-1] if sub else -y[-1])
        carry = c.both(same, c.xor(result[-1], x[-1]))
    return result, carry


def clamp(c, low, exceeded, sign=None):
    w = len(low)
    bound = bits(w, -1) if sign is None else (-sign,) * (w-1) + (sign,)
    return c.select(exceeded, bound, low)


def field_range(c, w, offset, size):
    # BitRange.fieldRange takes a natural sum, without wrapping.
    n = max(w.bit_length(), len(offset.word) + 1, len(size.word) + 1)
    end = c.add(resize(offset.word, n), resize(size.word, n))[0]
    return c.all((-offset.poison, -size.poison, c.any(size.word), -c.less(bits(n, w), end)))


def fixed_result(c, form, x, y, up):
    """FixOp.value on defined operands, and whether both directions fit."""
    signed, division, sat, scale, edge = form
    w = len(x)
    if scale > w - int(signed):
        raise Unsupported("fixed-point scale")
    negative = c.xor(x[-1], y[-1]) if signed else -1
    if signed:
        x = c.select(x[-1], c.negate(x), x)
        y = c.select(y[-1], c.negate(y), y)
    if division:
        base, rem = c.divide(resize(bits(scale, 0) + x, 2*w), resize(y, 2*w), False)
        fraction = c.any(rem)
    else:
        product = c.product(resize(x, 2*w), resize(y, 2*w))
        base, fraction = resize(product[scale:], 2*w), c.any(product[:scale])
    # Floor of a negative fraction rounds away from zero.
    away = c.both(fraction, c.xor(negative, up))
    rounded = c.add(base, resize((away,), 2*w))[0]
    bound = c.select(negative, bits(2*w, 1 << (w-1)), bits(2*w, (1 << (w-int(signed))) - 1))
    overflow = c.less(bound, rounded)
    # If only the other neighbour fits, it is exactly the bound.
    mag = c.select(overflow, bound[:w], rounded[:w])
    word = c.select(negative, c.negate(mag), mag)
    outside = c.less(bound, base) if edge else overflow
    both = c.either(c.less(base, bound), c.both(c.equal(base, bound), -fraction))
    zero = -c.any(y) if division else -1
    return Value(word, c.either(zero, -1 if sat else outside)), c.either(zero, both)


def decided(c, key, args):
    """Expr.decided for dynamic fields, wide conditions and fixed-point instructions."""
    if key == "TRUTH":
        x, poison = args[0]
        return c.either(poison, -c.any(x[1:]))
    if key in ("G_UBFX", "G_SBFX"):
        return field_range(c, len(args[0].word), args[1], args[2])
    form = fixed_point.parse(key)
    if not form or form[2]:
        return 1
    x, y = args[:2]
    _, fits = fixed_result(c, form, x.word, y.word, -1)
    return c.all((-x.poison, -y.poison, fits))


def traps(c, key, args):
    """Immediate UB belongs to the instruction, even if its result is dead."""
    if fixed_point.divides(key):
        form = fixed_point.parse(key)
        x, y, up = args
        invalid = c.any((y.poison, -c.any(y.word), up.poison))
        if form[2]:
            return invalid
        # FixOp.runs_one and fits_between reduce a poison dividend to
        # the two ends of its entire integer interval.
        def outside(word):
            return fixed_result(c, form, word, y.word, up.word[0])[0].poison

        w = len(x.word)
        low = -(1 << (w-1)) if form[0] else 0
        high = (1 << (w-int(form[0]))) - 1
        some = c.either(outside(bits(w, low)), outside(bits(w, high)))
        return c.either(invalid, c.mux(x.poison, some, outside(x.word)))
    key = key.partition("#")[0]
    if key not in ("G_UDIV", "G_UREM", "G_SDIV", "G_SREM", "G_UDIVREM", "G_SDIVREM"):
        return -1
    (x, px), (y, py) = args
    zero = c.either(py, -c.any(y))
    if key.startswith("G_U"):
        return zero
    minimum = c.equal(x, bits(len(x), 1 << (len(x)-1)))
    return c.either(zero, c.both(c.all(y), c.either(px, minimum)))


def operation(c, key, widths, args):
    w = widths[0]
    if any(not 1 <= n <= 128 and not packed_result(key, n) for n in widths):
        raise Unsupported(f"widths {widths}")
    op, _, extra = key.partition(":")
    x = args[0].word
    y = args[1].word if len(args) > 1 else None
    poison = c.any(a.poison for a in args)
    if op in ("COPY", "G_CONSTANT_FOLD_BARRIER", "G_BITCAST"):
        result = x
    elif op == "G_INTRINSIC" and extra.split(":")[-1] in (
            "llvm.amdgcn.mul.i24", "llvm.amdgcn.mul.u24", "llvm.amdgcn.mulhi.i24", "llvm.amdgcn.mulhi.u24"):
        signed = extra.endswith(".i24")
        full = c.product(resize(x[:24], 64, signed), resize(y[:24], 64, signed))
        result = full[32:] if ".mulhi." in extra else full[:w]
    elif op in ("G_SMIN", "G_UMIN", "G_SMAX", "G_UMAX"):
        pred = op[2].lower() + ("lt" if op.endswith("MIN") else "gt")
        result = c.select(compare(c, pred, x, y), x, y)
    elif op == "G_ORC_B":
        result = tuple(c.any(x[i:i+8]) for i in range(0, w, 8) for _ in range(8))
    elif op in ("G_SDIVREM", "G_UDIVREM"):
        return [Value(word, poison) for word in c.divide(x, y, op == "G_SDIVREM")]
    elif op in ("G_AND", "G_OR", "G_XOR"):
        gate = {"G_AND": c.both, "G_OR": c.either, "G_XOR": c.xor}[op]
        result = tuple(gate(a, b) for a, b in zip(x, y, strict=True))
    elif op in ("G_ADD", "G_SUB"):
        result = c.add(x, y, op == "G_SUB")[0]
    elif op == "G_ABS":
        result = c.select(x[-1], c.negate(x), x)
    elif op in ("G_ABDS", "G_ABDU"):
        less = compare(c, op[-1].lower() + "lt", x, y)
        delta = c.add(x, y, True)[0]
        result = c.select(less, c.negate(delta), delta)
    elif op in ("G_SCMP", "G_UCMP"):
        less = compare(c, op[2].lower() + "lt", x, y)
        result = (-c.equal(x, y),) + (less,) * (w-1)
    elif op in ("G_SAVGFLOOR", "G_UAVGFLOOR", "G_SAVGCEIL", "G_UAVGCEIL"):
        signed = op[2] == "S"
        bias = 1 if op.endswith("CEIL") else -1
        result = c.add(resize(x, w+1, signed), resize(y, w+1, signed), incoming=bias)[0][1:]
    elif op in ("G_UMULH", "G_SMULH"):
        signed = op == "G_SMULH"
        result = c.product(resize(x, 2*w, signed), resize(y, 2*w, signed))[w:]
    elif op == "G_PEXT":
        # Prepend each selected bit to the already packed higher bits.
        result = bits(w, 0)
        for bit, enabled in reversed(list(zip(x, y, strict=True))):
            result = c.select(enabled, (bit,) + result[:-1], result)
    elif op == "G_PDEP":
        pending, deposited = x, []
        for enabled in y:
            deposited.append(c.both(enabled, pending[0]))
            pending = c.select(enabled, pending[1:] + (-1,), pending)
        result = tuple(deposited)
    elif op in ("G_CLMUL", "G_CLMULH", "G_CLMULR"):
        start = {"G_CLMUL": 0, "G_CLMULH": w, "G_CLMULR": w-1}[op]
        product = [-1] * (2*w)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                if start <= i+j < start+w:
                    product[i+j] = c.xor(product[i+j], c.both(a, b))
        result = tuple(product[start:start+w])
    elif op in ("G_ROTL", "G_ROTR", "G_FSHL", "G_FSHR"):
        count = args[-1].word
        if w & (w-1) == 0:
            count = count[:w.bit_length()-1]
        elif w.bit_length() <= len(count):
            count = c.divide(count, bits(len(count), w), False)[1]
        right = op.endswith("R")
        pair = (x if op.startswith("G_ROT") else y) + x
        shifted = c.shift(pair, count, right)
        result = shifted[:w] if right else shifted[w:]
    elif op == "G_BITREVERSE":
        result = x[::-1]
    elif op == "G_BSWAP":
        result = tuple(bit for i in reversed(range(0, w, 8)) for bit in x[i:i+8])
    elif op == "G_CTPOP":
        result = bits(w, 0)
        for bit in x:
            result = c.add(result, resize((bit,), w))[0]
    elif op in ("G_CTLZ", "G_CTTZ", "G_CTLS", "G_CTLZ_ZERO_POISON", "G_CTTZ_ZERO_POISON"):
        if op.endswith("ZERO_POISON"):
            poison = c.either(poison, -c.any(x))
        if op == "G_CTLS":
            x = tuple(c.xor(bit, x[-1]) for bit in x[:-1])
        scan = x if op.startswith("G_CTTZ") else x[::-1]
        result = bits(w, len(scan))
        for i in reversed(range(len(scan))):
            result = c.select(scan[i], bits(w, i), result)
    elif op in ("G_TRUNC_SSAT_S", "G_TRUNC_SSAT_U", "G_TRUNC_USAT_U"):
        signed = op == "G_TRUNC_SSAT_S"
        exceeded = -c.equal(x, resize(x[:w], len(x), signed))
        result = clamp(c, x[:w], exceeded, x[-1] if signed else None)
        if op == "G_TRUNC_SSAT_U":
            result = c.select(x[-1], bits(w, 0), result)
    elif op in ("G_UBFX", "G_SBFX"):
        poison = c.either(args[0].poison, -field_range(c, w, args[1], args[2]))
        size = resize(args[2].word, max(w.bit_length(), len(args[2].word)))
        result = []
        for i, bit in enumerate(c.shift(x, y, right=True)):
            fill = result[-1] if i and op == "G_SBFX" else -1
            result.append(c.mux(c.less(bits(len(size), i), size), bit, fill))
        result = tuple(result)
    elif form := fixed_point.parse(key):
        if len(args) != 3 and not (len(args) == 2 and fixed_point.exact(key)):
            raise Unsupported("missing fixed-point rounding direction")
        up = args[2].word[0] if len(args) == 3 else -1
        item, _ = fixed_result(c, form, x, y, up)
        result, poison = item.word, c.either(poison, item.poison)
    elif op == "G_MUL":
        result = c.product(x, y)
    elif op in ("G_UADDO", "G_SADDO", "G_USUBO", "G_SSUBO", "G_UMULO", "G_SMULO"):
        result, flag = overflow(c, op[3:-1], x, y, op[2] == "S")
        return [Value(result, poison), Value((flag,), poison)]
    elif op in ("G_UADDE", "G_SADDE", "G_USUBE", "G_SSUBE"):
        result, flag = overflow(c, op[3:-1], x, y, op[2] == "S", args[2].word[0])
        return [Value(result, poison), Value((flag,), poison)]
    elif op in ("G_UADDSAT", "G_SADDSAT", "G_USUBSAT", "G_SSUBSAT"):
        signed = op[2] == "S"
        low, exceeded = overflow(c, op[3:6], x, y, signed)
        result = (c.select(exceeded, bits(w, 0), low) if op == "G_USUBSAT"
                  else clamp(c, low, exceeded, x[-1] if signed else None))
    elif op in ("G_SHL", "G_LSHR", "G_ASHR", "G_USHLSAT", "G_SSHLSAT"):
        if w.bit_length() <= len(y):
            poison = c.either(poison, -c.less(y, bits(len(y), w)))
        result = c.shift(x, y, op in ("G_LSHR", "G_ASHR"), op == "G_ASHR")
        if op.endswith("SAT"):
            signed = op == "G_SSHLSAT"
            restored = c.shift(result, y, True, signed)
            result = clamp(c, result, -c.equal(x, restored), x[-1] if signed else None)
    elif op == "G_ICMP":
        if extra not in ("eq", "ne", "slt", "sle", "sgt", "sge", "ult", "ule", "ugt", "uge"):
            raise Unsupported(key)
        result = (compare(c, extra, x, y),)
    elif op == "G_SELECT":
        result, selected = choose(c, x[0], args[1], args[2])
        poison = c.either(args[0].poison, selected)
    elif op == "require":
        result = y
        poison = c.either(poison, -x[0])
    elif op in ("G_TRUNC", "G_ZEXT", "G_SEXT", "TRUTH"):
        result = resize(x, w, op == "G_SEXT")
    elif op == "G_SEXT_INREG":
        result = resize(x[:int(extra)], w, True)
    elif op in ("G_UDIV", "G_UREM", "G_SDIV", "G_SREM"):
        result = c.divide(x, y, op[2] == "S")[int(op.endswith("REM"))]
    elif op == "G_MERGE_VALUES":
        result = tuple(bit for a in args for bit in a.word)
    elif op == "G_UNMERGE_VALUES":
        return [Value(x[i*w:(i+1)*w], poison) for i in range(len(widths))]
    elif op == "G_EXTRACT":
        result = x[int(extra):int(extra)+w]
    elif op == "G_INSERT":
        result = x[:int(extra)] + y + x[int(extra)+len(y):]
    elif op in region_convert.KEYS or op in ("G_FPEXT", "G_FPTRUNC"):
        from symbolic_float_arith import align, cast, from_integer, nan, to_integer
        if op in region_convert.FROM_INTEGER:
            result = from_integer(c, BY_WIDTH[w], x, region_convert.signed(op))
        elif op in region_convert.KEYS:
            result, bad = to_integer(c, BY_WIDTH[len(x)], x, w, region_convert.signed(op),
                                     op in region_convert.SATURATING)
            poison = c.either(poison, bad)
        else:
            # FPBits.resize quiets a NaN and aligns its payload at the high end.
            a, b = BY_WIDTH[len(x)], BY_WIDTH[w]
            payload = align(x[:a.frac], b.frac)
            quiet = payload[:-1] + (1,) * (w-b.frac) + (x[-1],)
            result = c.select(nan(c, a, x), quiet, cast(c, a, b, x))
    elif op in ("G_FNEG", "G_FABS"):
        result = x[:-1] + (-x[-1] if op == "G_FNEG" else -1,)
    elif op == "G_FCOPYSIGN":
        result = x[:-1] + (y[-1],)
    elif op == "G_IS_FPCLASS":
        result = (matches_mask(c, classes(c, x), int(extra)),)
    elif op == "G_FCMP":
        nan = c.any(classes(c, x)[:2] + classes(c, y)[:2])
        order = order_bit(c, nan, c.equal(x, y), -c.any(x[:-1] + y[:-1]), x[-1], y[-1], c.less(x, y))
        result = (matches_mask(c, order, float_ops.PREDICATES.index(extra)),)
    else:
        raise Unsupported("operation " + key)
    if len(result) != w or len(widths) != 1:
        raise Unsupported("result shape " + key)
    return [Value(result, poison)]


def site(c, tag, fields, read, coin):
    if tag == "pick":
        return Value(coin)
    if tag == "anyext":
        x, poison = read(fields.v, fields.src)
        return Value(x + coin[fields.v:], poison)
    src = read(fields.w, fields.src)
    if tag == "freeze":
        return Value(c.select(src.poison, coin, src.word))
    if tag == "use":
        return operation(c, "G_SELECT", [fields.w], [read(1, fields.flag), Value(coin), src])[0]
    raise Unsupported("choice " + tag)
