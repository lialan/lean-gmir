"""Lower fixed integer girs expressions into one ordered, stable scalar tuple."""
import sys

from candidates import proof_identity, prove
from catalog import Graph, TOOL, literal
from worker import canonical, issue, replay, require

sys.path.insert(0, str(TOOL))
from girs import ir, ops, vector


REDUCTIONS = {"G_VECREDUCE_" + name for name in ops.VECREDUCE_INT}
SCALAR = {"G_SELECT", "G_SUB", *ops.VECREDUCE_INT.values()}
BASIC = SCALAR | REDUCTIONS | {"G_BUILD_VECTOR", "G_CONCAT_VECTORS"}
ELEMENT = {"G_EXTRACT_VECTOR_ELT", "G_INSERT_VECTOR_ELT"}
INDEXED = ELEMENT | {"G_EXTRACT_SUBVECTOR", "G_INSERT_SUBVECTOR"}


class Lanes(vector.Lanes):
    def _of(self, expr):
        result = super()._of(expr)
        if expr[0] != "G_EXTRACT_VECTOR_ELT":
            return result
        # Match exactly the exhaustive chain proved in VectorIndex.lean
        # before replacing the unreachable undefined fallback.
        _, w, v, index = expr
        idx, = self.of(index)
        iw = self.scalar_width(idx)
        expected = ("G_IMPLICIT_DEF",w)
        defined = ("const",w,0)
        for j, lane in reversed(list(enumerate(self.of(v)))):
            test = ("G_ICMP:eq",1,idx,("const",iw,j))
            expected = ("G_SELECT",w,test,lane,expected)
            defined = ("G_SELECT",w,test,lane,defined)
        require(result == (expected,), "non-exhaustive lane expansion")
        return (defined,)


def lower(widths, source, target):
    def check_type(t):
        require(type(t) is int and 1 <= ops.elem(t) <= 256 and
                (ops.lanes(t) == 0 or 2 <= ops.lanes(t) <= 8), "unsupported scalar or vector type")

    def check(expr):
        key, t, *args = expr
        if key == "var":
            require(not args and type(t) is int and 0 <= t < len(widths), "vector input")
            return widths[t]
        check_type(t)
        name, sep, attr = key.partition(":")
        if name == "G_SHUFFLE_VECTOR":
            require(all(i.isdecimal() for i in attr.split(".")), "undefined shuffle")
        else:
            require((name in INDEXED and attr.isdecimal()) or
                    (name in BASIC | ELEMENT and not sep), "unsupported vector operator")
        types = [check(a) for a in args]
        require(ops.typecheck(key,t,types), "vector signature")
        if name in ELEMENT and not sep:
            require(1 << types[-1] == ops.lanes(types[0]), "non-exhaustive index domain")
        if name in REDUCTIONS:
            require(t == ops.elem(types[0]), "undefined high reduction bits")
        if name == "G_SELECT":
            require(ops.elem(types[0]) == 1, "non-i1 vector condition")
        return t

    for w in widths:
        check_type(w)
    require(check(source) == check(target) and vector.has_vector(widths,source,target),
            "vector result type")
    lanes = Lanes(widths)
    require(len(lanes.svw) <= 16, "scalar input budget")

    def scalar(expr):
        if ir.is_var(expr):
            return ["in",expr[1],lanes.svw[expr[1]]]
        key, w, *args = expr
        if key == "const":
            return literal(w,args[0])
        require((key in SCALAR or key == "G_ICMP:eq") and not ops.lanes(w), "unexpected scalar expression")
        return key, w, [scalar(a) for a in args]

    pairs = [(scalar(a),scalar(b)) for a,b in zip(lanes.of(source),lanes.of(target),strict=True)]
    require(len(pairs) == max(1,ops.lanes(ir.width(source,widths))), "missing result lane")
    return Graph().dag(lanes.svw, ["true"], pairs), lanes.origin


def verify(widths, source, target, saved=None):
    dag, origins = lower(widths, source, target)
    request = dict(widths=widths, source=source, target=target)
    result = dict(**proof_identity(), request=request, origins=origins, dag=dag, proofs=prove([dag]))
    if saved is None:
        saved = dict(result, proofs=prove([dag]))
    require(canonical(saved) == canonical(result), "changed vector evidence")
    return result


def feedback(widths, source, target, witness, saved=None):
    """Project a checked scalar witness back to one value and fact set per register."""
    dag, origins = lower(widths, source, target)
    require(len(witness) == len(origins), "vector witness arity")
    lanes = vector.Lanes(widths)
    for group in lanes.var_lanes:
        require(all(witness[k][1:] == witness[group[0]][1:] for k in group),
                "inconsistent register masks")
    jobs = [dict(dag=dag, samples=[witness])]
    request = dict(widths=widths, source=source, target=target, origins=origins)
    evidence = issue(jobs) if saved is None else saved["evidence"]
    cert, = replay(jobs, evidence)
    require(cert["status"] == "refuted" and canonical(cert["witness"]) == canonical(witness),
            "missing vector refutation")
    env, facts = [], []
    for group in lanes.var_lanes:
        values = tuple(None if witness[k][0] == "poison" else int(witness[k][0],16)
                       for k in group)
        env.append(values if len(group) > 1 else values[0])
        z, o = witness[group[0]][1:]
        facts.append((int(z,16), int(o,16)) + (() if None in values else (True,)))
    vw, rw = vector.precond_widths(widths, ir.width(source,widths))
    result = dict(request=request, evidence=evidence, env=tuple(env), counterexample=(vw,tuple(facts),rw))
    if saved is not None:
        require(canonical(result) == canonical(saved), "changed vector feedback")
    return result
