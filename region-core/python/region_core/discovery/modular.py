"""Affine transfer closure over Z/(2^32). Rows are coefficients of formal
indeterminates. The first coordinate homogenizes the constant term.
"""

W = 32
MOD = 1 << W
M32 = MOD - 1


def add(x, y, scale=1):
    return tuple((a + scale * b) & M32 for a, b in zip(x, y, strict=True))


def mul(x, k):
    return tuple(a * k & M32 for a in x)


def basis(rows, width):
    """Row Howell reduction. Only the odd part of a pivot is invertible.
    Carry the annihilator multiple into the remaining columns as well.
    """
    pending = list(rows)
    done = []
    for i in range(width):
        if not any(r[i] for r in pending):
            continue
        pivot = min((r for r in pending if r[i]), key=lambda r: r[i] & -r[i])
        pending.remove(pivot)
        d = pivot[i] & -pivot[i]
        pivot = mul(pivot, pow(pivot[i] // d, -1, MOD))
        pending = [add(r, pivot, -(r[i] // d)) for r in pending]
        if d > 1:
            pending.append(mul(pivot, MOD // d))
        done = [add(r, pivot, -((r[i] + d // 2) // d)) for r in done]
        done.append(pivot)
    return done


def equations(rows, width):
    """Intersect the module of possible relation coefficients with each
    homogeneous equation. Put register pivots before the constant.
    """
    free = [tuple(int(i == j) for i in range(width)) for j in range(width)]
    for r in rows:
        values = [sum(a * b for a, b in zip(r, x, strict=True)) & M32 for x in free]
        if not any(values):
            continue
        i = min((j for j, v in enumerate(values) if v), key=lambda j: values[j] & -values[j])
        v = values.pop(i)
        d = v & -v
        p = mul(free.pop(i), pow(v // d, -1, MOD))
        free = [add(x, p, -(k // d)) for k, x in zip(values, free, strict=True)]
        if d > 1:
            free.append(mul(p, MOD // d))
    return basis([x[1:] + x[:1] for x in free], width)


def linear(e, env):
    """Sparse affine form, with equal non-linear subterms sharing a symbol."""
    if e in env:
        return env[e]
    op = e[0]
    if op == "c":
        return {None: int(e[1])}
    if op in ("o", "n", "v"):
        return {e: 1}
    if op in ("add", "sub"):
        out = linear(e[1], env).copy()
        for x, k in linear(e[2], env).items():
            out[x] = (out.get(x, 0) + (k if op == "add" else -k)) & M32
        return {x: k for x, k in out.items() if k}
    if op == "and" and e[2][0] == "c":
        mask, term = e[2][1], e[1]
        while term[0] == "and" and term[2][0] == "c":
            mask &= term[2][1]
            term = term[1]
        if not mask:
            return {}
        if mask == M32:
            return linear(term, env)
        e = ("and", term, ("c", mask))
    args = tuple(frozenset(linear(x, env).items()) for x in e[1:])
    if op in ("and", "xor") and args[0] == args[1]:
        return dict(args[0]) if op == "and" else {}
    return {(op, frozenset(args) if op in ("and", "xor") else args): 1}


def delta(term, after):
    change = linear(("sub", after, term), {})
    if set(change) <= {None}:
        k = change.get(None, 0)
        return k if k < MOD // 2 else k - MOD


def image(terms, env):
    forms = [{None: 1}] + [linear(e, env) for e in terms]
    return [tuple(f.get(sym, 0) for f in forms) for sym in dict.fromkeys(x for f in forms for x in f)]


def invariant(variables, initial, steps):
    """Least affine module containing the initialization and closed under
    every transfer. Nonlinear operations may enlarge the module. Each
    strict inclusion increases its length, bounded by W * dimension.
    """
    width = len(variables) + 1
    rows = basis([r for init in initial for r in image(init, {})], width)
    while steps:
        env = {x: {None if not j else j: r[i] for j, r in enumerate(rows) if r[i]}
               for i, x in enumerate(variables, 1)}
        larger = basis(rows + [r for step in steps for r in image(step, env)], width)
        if rows == larger:
            break
        rows = larger
    return equations(rows, width)


def atom(row, terms):
    """Factor out a common power of two as equality of the remaining bits."""
    d = min(x & -x for x in row if x)
    modulus = MOD // d
    pivot = next(i for i, x in enumerate(row) if x & d)
    if pivot == len(terms):
        return None
    inv = pow(row[pivot] // d, -1, modulus)
    coeffs = [(-x // d * inv) % modulus for x in row]
    pos, neg = [], []
    for i, k in enumerate(coeffs[:-1]):
        if i == pivot:
            continue
        # The closed Lean syntax has addition but no scalar multiplication.
        if min(k, modulus - k) > W:
            return None
        if k <= modulus // 2:
            pos.extend([terms[i]] * k)
        else:
            neg.extend([terms[i]] * (modulus - k))
    rhs = None
    for t in pos:
        rhs = t if rhs is None else ("add", rhs, t)
    k = coeffs[-1]
    if rhs is None:
        rhs = ("c", k)
    elif k:
        rhs = ("add", rhs, ("c", k)) if k < modulus // 2 else ("sub", rhs, ("c", modulus - k))
    for t in neg:
        rhs = ("sub", rhs, t)
    lhs = terms[pivot]
    if d > 1:
        lhs = ("and", lhs, ("c", modulus - 1))
        if rhs[0] != "c":
            rhs = ("and", rhs, ("c", modulus - 1))
    return ("eq", W, lhs, rhs)
