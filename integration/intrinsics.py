"""Signatures and Lean equalities for the AMDGCN regression tests."""
from worker import require

FP = {16:"half", 32:"float", 64:"double"}


def signatures():
    for w in (32,64):
        for op in ("mul.u24","mul.i24"):
            yield op, w, [32,32], ""
        for op in ("ubfe","sbfe"):
            yield op, w, [w,32,32], f".i{w}"
    for w in FP:
        yield "class", 1, [w,32], f".f{w}"
        yield "frexp.mant", w, [w], f".f{w}"
        yield "frexp.exp", min(w,32), [w], f".i{min(w,32)}.f{w}"
    yield "cvt.off.f32.i4", 32, [32], ""
    for op in ("mulhi.u24","mulhi.i24"):
        yield op, 32, [32,32], ""


def observation(op, w, ws, xs, ref):
    require(any((op,w,ws) == s[:3] for s in signatures()), "intrinsic signature")
    require(type(ref) is int and 0 <= ref < 1 << w and len(xs) == len(ws) and
            all(type(x) is int and 0 <= x < 1 << k for k,x in zip(ws,xs)), "intrinsic literal")
    return f'AMDGCN.eval "{op}" {w} {ws} {xs} = Except.ok ({ref}#{w})'
