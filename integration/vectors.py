"""Lower fixed integer girs expressions into one ordered, stable scalar tuple."""
import re
import sys

from candidates import proof_identity, prove, prove_chunk
from catalog import Graph, TOOL, literal
from worker import call, canonical, issue, replay, require

sys.path.insert(0, str(TOOL))
from girs import ir, ops, synth, vector


REDUCTIONS = {"G_VECREDUCE_" + name for name in ops.VECREDUCE_INT}
SCALAR = {"G_" + name for name in """
ADD SUB MUL AND OR XOR SMAX SMIN UMAX UMIN SELECT ABS
UADDSAT SADDSAT USUBSAT SSUBSAT ABDS ABDU UMULH SMULH CLMUL CLMULH CLMULR
UAVGFLOOR SAVGFLOOR UAVGCEIL SAVGCEIL SHL USHLSAT SSHLSAT ROTL ROTR LSHR ASHR
SCMP UCMP BITREVERSE CTLZ CTLZ_ZERO_POISON CTTZ CTTZ_ZERO_POISON CTLS CTPOP
ZEXT SEXT TRUNC BSWAP TRUNC_SSAT_S TRUNC_SSAT_U TRUNC_USAT_U FSHL FSHR
""".split()}
OVERFLOW = {"G_" + op for op in ("UADDO","SADDO","USUBO","SSUBO","UMULO","SMULO")}
DIVREM = {"G_UDIVREM","G_SDIVREM"}
DIVISION = DIVREM | {"G_UDIV","G_SDIV","G_UREM","G_SREM"}
SCALAR.update(OVERFLOW | DIVISION)
SCALAR.update(op+"#1" for op in OVERFLOW | DIVREM)
SCALAR.update("G_ICMP:" + p for p in "eq ne slt sgt ult ugt sle sge ule uge".split())
BUILD = {"G_BUILD_VECTOR", "G_BUILD_VECTOR_TRUNC", "G_CONCAT_VECTORS"}
BASIC = REDUCTIONS | BUILD | {"G_VECTOR_COMPRESS"}
ELEMENT = {"G_EXTRACT_VECTOR_ELT", "G_INSERT_VECTOR_ELT"}
INDEXED = ELEMENT | {"G_EXTRACT_SUBVECTOR", "G_INSERT_SUBVECTOR"}


def scalar_op(key):
    return key in SCALAR or bool(re.fullmatch(r"G_SEXT_INREG:[1-9][0-9]{0,2}",key))


class Lanes(vector.Lanes):
    def __init__(self, widths):
        super().__init__(widths)
        groups, origins, bits = [], [], []
        for i, t in enumerate(widths):
            n = ops.lanes(t)
            groups.append(tuple(range(len(bits),len(bits)+max(1,n))))
            origins.extend((i,j if n else None) for j in range(max(1,n)))
            bits.extend([ops.elem(t)] * max(1,n))
        require((self.var_lanes,self.origin,self.svw) == (groups,origins,bits),
                "unexpected lane bindings")

    def _of(self, expr):
        result = super()._of(expr)
        name, _, attr = expr[0].partition(":")
        if name in BUILD or name == "G_SHUFFLE_VECTOR" or (name in INDEXED and attr):
            groups = [self.of(arg) for arg in expr[2:]]
            if name in INDEXED:
                start = int(attr)
                if name.startswith("G_EXTRACT_"):
                    count = max(1,ops.lanes(expr[1]))
                    expected = groups[0][start:start+count]
                else:
                    base, part = groups
                    expected = base[:start] + part + base[start+len(part):]
            else:
                flat = tuple(x for group in groups for x in group)
                if name == "G_SHUFFLE_VECTOR":
                    expected = tuple(flat[int(i)] for i in attr.split("."))
                elif name == "G_BUILD_VECTOR_TRUNC":
                    expected = tuple(("G_TRUNC",ops.elem(expr[1]),x) for x in flat)
                else:
                    expected = flat
            require(result == expected, "unexpected lane routing")
            return result
        if expr[0] == "G_BITCAST:r" or name.partition("#")[0] == "G_UNMERGE_VALUES":
            _, t, source = expr
            lanes = self.of(source)
            a, b = ops.elem(ir.width(source,self.vw)), ops.elem(t)
            if a == b:
                expected = lanes
            elif a > b:
                expected = tuple((ops.make_key("G_UNMERGE_VALUES",None,j),b,x)
                                 for x in lanes for j in range(a//b))
            else:
                n = b//a
                expected = tuple(("G_MERGE_VALUES",b,*lanes[j:j+n])
                                 for j in range(0,len(lanes),n))
            if name != "G_BITCAST":
                count = max(1,ops.lanes(t))
                start = ops.parse(name)[2] * count
                expected = expected[start:start+count]
            require(result == expected, "unexpected little-endian regroup")
            return result
        if name == "G_VECTOR_COMPRESS":
            values, mask, fill = (self.of(arg) for arg in expr[2:])
            w = ops.elem(expr[1])
            # At each suffix, track the first j+1 selected lanes. If there
            # are too few, output j retains its own passthrough value.
            require(len(result) == len(fill), "incomplete vector compression")
            choices = list(zip(mask,values,strict=True))
            for j, fallback in enumerate(fill):
                suffix = [fallback] * (j+1)
                for bit, value in reversed(choices):
                    suffix = [("G_SELECT",w,bit,t,f)
                              for t,f in zip([value]+suffix[:-1],suffix,strict=True)]
                require(result[j] == suffix[j], "unexpected vector compression")
            return result
        if expr[0] not in ELEMENT:
            if name == "var":
                expected = tuple(("var",i) for i in self.var_lanes[expr[1]])
            elif name == "const":
                expected = (expr,)
            elif name in REDUCTIONS:
                acc, *rest = self.of(expr[2])
                op = "G_" + name.removeprefix("G_VECREDUCE_")
                for lane in rest:
                    acc = (op,expr[1],acc,lane)
                expected = (acc,)
            else:
                require(scalar_op(expr[0]), "unexpected lane operator")
                groups = [self.of(arg) for arg in expr[2:]]
                expected = tuple((expr[0],ops.elem(expr[1]),
                                  *(g[i] if len(g) > 1 else g[0] for g in groups))
                                 for i in range(max(1,ops.lanes(expr[1]))))
            require(result == expected, "unexpected lane expansion")
            # Projection can discard a trapping lane before the scalar decoder
            # sees it. Enforce its literal domain for every original lane.
            op = name.partition("#")[0]
            if op in DIVISION:
                for _, w, x, d in result:
                    require(ir.is_const(d) and d[2] != 0, "unsupported divisor")
                    if op.startswith("G_S") and d[2] == (1 << w) - 1:
                        require(ir.is_const(x) and x[2] != 1 << (w-1), "unsupported divisor")
            return result
        # Check the consumer expansion before dropping any unreachable
        # fallback. The matching bounds are proved in VectorIndex.lean.
        op, w, v, *_, index = expr
        idx, = self.of(index)
        iw = self.scalar_width(idx)
        lanes = self.of(v)
        if op == "G_INSERT_VECTOR_ELT":
            value, = self.of(expr[3])
            ew = ops.elem(w)
            inside = ("G_ICMP:ult",1,idx,("const",iw,len(lanes)))
            expected, defined = [], []
            for j, old in enumerate(lanes):
                if j >= 1 << iw:
                    expected.append(old)
                    defined.append(old)
                    continue
                test = ("G_ICMP:eq",1,idx,("const",iw,j))
                checked = old
                if len(lanes) < 1 << iw:
                    checked = ("G_SELECT",ew,inside,old,("G_IMPLICIT_DEF",ew))
                expected.append(("G_SELECT",ew,test,value,checked))
                defined.append(("G_SELECT",ew,test,value,old))
            require(result == tuple(expected), "unexpected insert lane expansion")
            return tuple(defined)
        expected = ("G_IMPLICIT_DEF",w)
        defined = ("const",w,0)
        for j, lane in reversed(list(enumerate(lanes[:1 << iw]))):
            test = ("G_ICMP:eq",1,idx,("const",iw,j))
            expected = ("G_SELECT",w,test,lane,expected)
            defined = ("G_SELECT",w,test,lane,defined)
        require(result == (expected,), "non-exhaustive lane expansion")
        return (defined,)


def lower(widths, source, target, *, defined=None):
    return lower_pairs(widths, [(source,target)], defined=defined)


def lower_pairs(widths, outputs, *, defined=None):
    """Flatten live-outs in result order, then lane order, sharing one graph."""
    def check_type(t):
        require(type(t) is int and 1 <= ops.elem(t) <= 256 and
                (ops.lanes(t) == 0 or 2 <= ops.lanes(t) <= 8), "unsupported scalar or vector type")

    def check(expr):
        key, t, *args = expr
        if key == "var":
            require(not args and type(t) is int and 0 <= t < len(widths), "vector input")
            return widths[t]
        check_type(t)
        if key == "const":
            require(not ops.lanes(t) and len(args) == 1 and type(args[0]) is int
                    and 0 <= args[0] < 1 << t, "vector scalar literal")
            return t
        name, sep, attr = key.partition(":")
        if name.partition("#")[0] == "G_UNMERGE_VALUES":
            _, marker, slot = name.partition("#")
            require(not sep and (not marker or slot.isdecimal()), "invalid unmerge slot")
        elif name == "G_SHUFFLE_VECTOR":
            require(all(i.isdecimal() for i in attr.split(".")), "undefined shuffle")
        else:
            require(scalar_op(key) or key == "G_BITCAST:r" or (name in INDEXED and attr.isdecimal()) or
                    (name in BASIC | ELEMENT and not sep), "unsupported vector operator")
        types = [check(a) for a in args]
        if name.partition("#")[0] == "G_UNMERGE_VALUES":
            require(len(types) == 1 and ops.lanes(types[0]), "expected vector input")
        require(ops.typecheck(key,t,types), "vector signature")
        if name in ELEMENT and not sep:
            n, limit = ops.lanes(types[0]), 1 << types[-1]
            idx = args[-1]
            masked = idx[0] == "G_AND" and ir.is_const(idx[3]) and idx[3][2] < n
            extended = idx[0] == "G_ZEXT" and 1 << ir.width(idx[2],widths) <= n
            remainder = idx[0] == "G_UREM" and ir.is_const(idx[3]) and 0 < idx[3][2] <= n
            if limit < n and name == "G_INSERT_VECTOR_ELT":
                # The consumer leaves unreachable lanes untouched even for
                # poison. Require a defined index for this expansion.
                require(idx == ("var",defined), "unproved index domain")
            require(limit <= n or masked or extended or remainder, "unproved index domain")
        if name in REDUCTIONS:
            require(t == ops.elem(types[0]), "undefined high reduction bits")
        if name == "G_SELECT":
            require(ops.elem(types[0]) == 1, "non-i1 vector condition")
        return t

    for w in widths:
        check_type(w)
    count = 0
    outputs = list(outputs)
    for source, target in outputs:
        t = check(source)
        require(t == check(target), "vector result type")
        count += max(1,ops.lanes(t))
    require(1 <= count <= 64 and vector.has_vector(widths,*(x for pair in outputs for x in pair)),
            "vector output domain")
    lanes = Lanes(widths)
    require(len(lanes.svw) <= 16, "scalar input budget")

    graph = Graph()

    def scalar(expr):
        if ir.is_var(expr):
            return ["in",expr[1],lanes.svw[expr[1]]]
        key, w, *args = expr
        if key == "const":
            return literal(w,args[0])
        op = key.partition("#")[0]
        if op == "G_UNMERGE_VALUES" or op in OVERFLOW or op in DIVREM:
            slot = ops.parse(key)[2]
            width = lanes.scalar_width(args[0])
            if op == "G_UNMERGE_VALUES":
                require(2 <= width // w <= 64, "scalar result budget")
                results = [w] * (width // w)
            else:
                results = [width,width if op in DIVREM else 1]
            require(0 <= slot < len(results) and results[slot] == w, "scalar result slot")
            node = [op,results,[scalar(a) for a in args]]
            if node not in graph.nodes:
                graph.nodes.append(node)
            return ["n",graph.nodes.index(node),slot]
        require((scalar_op(key) or key == "G_MERGE_VALUES") and
                not ops.lanes(w), "unexpected scalar expression")
        return graph.visit((key, w, [scalar(a) for a in args]))

    pairs = [(scalar(a),scalar(b)) for source,target in outputs
             for a,b in zip(lanes.of(source),lanes.of(target),strict=True)]
    require(len(pairs) == count, "missing result lane")
    guard = ["true"]
    if defined is not None:
        require(type(defined) is int and 0 <= defined < len(widths), "guard register")
        group = lanes.var_lanes[defined]
        require(len(group) <= 3, "guard atom budget")
        atoms = [["defined",lanes.svw[i],i] for i in group]
        guard = atoms.pop()
        for atom in reversed(atoms):
            guard = ["and",atom,guard]
    return graph.dag(lanes.svw, guard, pairs), lanes.origin


def verify(widths, source, target, saved=None, *, defined=None):
    dag, origins = lower(widths, source, target, defined=defined)
    request = dict(widths=widths, source=source, target=target, defined=defined)
    result = dict(**proof_identity(), request=request, origins=origins, dag=dag, proofs=prove([dag]))
    if saved is None:
        saved = dict(result, proofs=prove([dag]))
    require(canonical(saved) == canonical(result), "changed vector evidence")
    return result


def feedback(widths, source, target, witness, saved=None, *, defined=None):
    """Project a checked scalar witness back to one value and fact set per register."""
    dag, origins = lower(widths, source, target, defined=defined)
    require(len(witness) == len(origins), "vector witness arity")
    lanes = Lanes(widths)
    for group in lanes.var_lanes:
        require(all(witness[k][1:] == witness[group[0]][1:] for k in group),
                "inconsistent register masks")
    jobs = [dict(dag=dag, samples=[witness])]
    request = dict(widths=widths, source=source, target=target, defined=defined, origins=origins)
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


def synthesize(widths, source, target, facts, samples):
    """Search one fixed schedule for an unconditional or single definedness guard."""
    from types import SimpleNamespace

    schedule = [(source, target, widths, {})]
    backend = SimpleNamespace(calls=0)
    rejected = []

    def check(sched, dnf, counter, const_vars):
        require(sched == schedule and not const_vars, "unexpected vector schedule")
        pred, = dnf
        if pred:
            atom, = pred
            if atom[0] != "def" or ops.lanes(widths[atom[1]]) > 3:
                return "unknown", None
            defined = atom[1]
        else:
            defined = None
        counter.calls += 1
        dag, _ = lower(widths, source, target, defined=defined)
        reply, = call("evalBatch", [dict(dag=dag, samples=samples)])
        for row, witness in zip(reply["rows"], samples, strict=True):
            if row["guard"] and not row["refines"]:
                result = feedback(widths, source, target, witness, defined=defined)
                rejected.append(result)
                return "invalid", result["counterexample"]
        probe, = prove_chunk([dag], probe=True)
        if "diagnostic" in probe:
            return "unknown", None
        return "valid", verify(widths, source, target, defined=defined)

    vw, rw = vector.precond_widths(widths, ir.width(source,widths))
    valid, stats = synth.synthesize_precondition(
        source, target, widths, facts, schedule, backend, synth.SynthLimits(max_atoms=1),
        fvw=vw, frw=rw, verify_fn=check)
    return valid, stats, rejected
