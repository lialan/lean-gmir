"""Read a pure scalar SSA rewrite. Lean checks the resulting typed DAG."""
import json
import re

from worker import call, canonical, unique


class Invalid(ValueError):
    pass


class Unsupported(ValueError):
    pass


def expect(condition, message):
    if not condition:
        raise Invalid(message)


def invalid_number(value):
    raise Invalid(f"invalid JSON number {value}")


def parse(text):
    try:
        return json.loads(text, object_pairs_hook=unique, parse_float=invalid_number,
                          parse_constant=invalid_number)
    except (ValueError, RecursionError) as e:
        raise Invalid(str(e)) from e


def array(value, size=None):
    expect(type(value) is list and (size is None or len(value) == size),
           f"expected array of length {size}" if size is not None else "expected array")
    return value


def name(value):
    expect(type(value) is str and re.fullmatch(r"%[a-zA-Z_]\w*", value, re.ASCII),
           "expected SSA name")
    return value


def width(w):
    expect(type(w) is int and w > 0, "expected positive integer width")
    if w > 256:
        raise Unsupported("width above 256")
    return w


def bits(w, s):
    expect(type(s) is str and len(s) == (w+3)//4 and re.fullmatch("[0-9a-f]+", s)
           and int(s, 16) < 1 << w, f"expected {w}-bit hexadecimal value")
    return s


def guard(g, inputs, limit=3):
    expect(array(g) and type(g[0]) is str, "expected guard")
    op, *args = g
    if op == "true":
        array(args, 0)
        return g
    if op == "and" and limit > 1:
        left, right = array(args, 2)
        return [op, guard(left, inputs, 1), guard(right, inputs, limit-1)]
    if op not in ("zero", "ones", "defined", "required", "masks", "ult"):
        raise Unsupported("guard " + op)
    array(args, {"required":2, "masks":3, "ult":2}.get(op, 1))
    expect(name(args[0]) in inputs, "unknown guard input")
    _, i, w = inputs[args[0]]
    result = [op, w, i]
    if op == "required":
        result.append(bits(w, args[1]))
    if op in ("masks", "ult"):
        expect(name(args[1]) in inputs, "unknown guard input")
        result.append(inputs[args[1]][1])
        if op == "masks":
            expect(type(args[2]) is bool, "mask polarity")
            result.append(args[2])
    return result


OPS = {"G_" + op for op in """
AND OR XOR ADD SUB MUL SDIV UDIV SREM UREM SDIVREM UDIVREM SMAX SMIN UMAX UMIN ABS SHL ASHR LSHR ROTL ROTR
UADDSAT SADDSAT USUBSAT SSUBSAT USHLSAT SSHLSAT UMULH SMULH SCMP UCMP
UAVGFLOOR UAVGCEIL SAVGFLOOR SAVGCEIL ABDS ABDU CLMUL CLMULH CLMULR
FSHL FSHR SBFX UBFX TRUNC_SSAT_S TRUNC_SSAT_U TRUNC_USAT_U
BSWAP BITREVERSE TRUNC ZEXT SEXT SELECT MERGE_VALUES UNMERGE_VALUES
UADDO SADDO USUBO SSUBO UMULO SMULO UADDE SADDE USUBE SSUBE
CTPOP CTLZ CTTZ CTLS CTLZ_ZERO_POISON CTTZ_ZERO_POISON
FNEG FABS FCOPYSIGN
""".split()}
OPS.update("G_ICMP:" + p for p in "eq ne slt sgt ult ugt sle sge ule uge".split())


CONVERSIONS = {"G_" + op for op in """
FPTOSI FPTOUI SITOFP UITOFP FPTOSI_SAT FPTOUI_SAT FPEXT FPTRUNC
""".split()}
OPS.update(CONVERSIONS)


def check_conversion(op, ws, args, nodes):
    if len(ws) != 1 or len(args) != 1:
        raise Invalid("conversion signature")
    kind, i, slot = args[0]
    src = nodes[i][1][slot] if kind == "n" else i if kind == "lit" else slot
    if op in ("G_FPTOSI","G_FPTOUI"):
        if src != 32 or ws != [32]:
            raise Unsupported("expected binary32 to i32")
    elif op in ("G_FPEXT","G_FPTRUNC","G_FPTOSI_SAT","G_FPTOUI_SAT"):
        if src not in (16,32,64) or (op in ("G_FPEXT","G_FPTRUNC") and ws[0] not in (16,32,64)):
            raise Unsupported("expected binary16, binary32 or binary64")
    elif src > 64 or ws[0] not in (16,32,64):
        raise Unsupported("expected at most 64 bits to binary16, binary32 or binary64")


def lower(text):
    expect(len(text.encode()) <= 65536, "rewrite too large")
    obj = parse(text)
    expect(type(obj) is dict and obj.keys() == {"inputs","guard","source","target","outputs"},
           "expected inputs, guard, source, target and outputs")
    inputs = {}
    for i, binding in enumerate(array(obj["inputs"])):
        x, w = array(binding, 2)
        expect(name(x) not in inputs, "duplicate input")
        inputs[x] = ["in", i, width(w)]
    if len(inputs) > 16 or len(array(obj["outputs"])) > 8:
        raise Unsupported("too many inputs or outputs")
    expect(obj["outputs"], "missing live-outs")
    nodes, indices = [], {}

    def side(key):
        definitions, emitted = {}, {}
        if len(array(obj[key])) > 64:
            raise Unsupported("too many instructions")
        for stmt in obj[key]:
            x, op, ws, args = array(stmt, 4)
            expect(name(x) not in definitions and x not in inputs, "duplicate definition")
            expect(type(op) is str, "expected opcode")
            if op.partition(":")[0] in ("G_EXTRACT", "G_INSERT", "G_SEXT_INREG"):
                expect(re.fullmatch(r"G_[A-Z_]+:(0|[1-9][0-9]{0,2})", op), "invalid immediate")
            elif op.partition(":")[0] == "G_IS_FPCLASS":
                expect(re.fullmatch(r"G_IS_FPCLASS:(0|[1-9][0-9]{0,3})", op), "invalid class mask")
            elif op.startswith("G_FCMP:"):
                expect(re.fullmatch(r"G_FCMP:[a-z]+", op), "invalid comparison predicate")
            elif op not in OPS:
                raise Unsupported(op)
            expect(array(ws) and len(ws) <= 8 and len(array(args)) <= 8, "instruction shape")
            for w in ws:
                width(w)
            for a in args:
                if type(a) is not list:
                    expect(type(a) is str and (a in inputs or a.partition(".")[0] in definitions),
                           "undefined or forward reference")
            if op in ("G_SBFX", "G_UBFX") and len(args) == 3 and any(
                    type(a) is not list for a in args[1:]):
                raise Unsupported("variable bitfield range")
            definitions[x] = (op, ws, args)

        def ref(a):
            if type(a) is list:
                tag, w, lit = array(a, 3)
                expect(tag == "lit", "expected literal")
                return [tag, width(w), bits(w, lit)]
            expect(type(a) is str, "expected reference")
            x, sep, suffix = a.partition(".")
            if a in inputs:
                return inputs[a]
            expect(x in definitions and (not sep or re.fullmatch("[0-7]", suffix)),
                   f"unknown value or invalid result slot {a}")
            op, ws, args = definitions[x]
            slot = int(suffix or 0)
            expect(slot < len(ws), f"invalid result slot {a}")
            if x not in emitted:
                node = [op, ws, [ref(arg) for arg in args]]
                if op in CONVERSIONS:
                    check_conversion(op, ws, node[2], nodes)
                k = canonical(node)
                if k not in indices:
                    indices[k] = len(nodes)
                    nodes.append(node)
                emitted[x] = indices[k]
            return ["n", emitted[x], slot]
        return ref, definitions.keys(), emitted.keys()

    src, dst = side("source"), side("target")
    outputs = [[src[0](s), dst[0](t)] for s,t in (array(o, 2) for o in obj["outputs"])]
    for _, defs, used in (src, dst):
        expect(used == defs, "dead definition")
    if len(nodes) > 64:
        raise Unsupported("too many nodes")
    dag = dict(inputs=[a[2] for a in inputs.values()], guard=guard(obj["guard"], inputs),
               nodes=nodes, outputs=outputs)
    evaluate(dag, [])
    return list(inputs), dag


def evaluate(dag, samples):
    result, = call("evalBatch", [dict(dag=dag, samples=samples)])
    if "diagnostic" in result:
        reason = result["reason"]
        if reason in ("expression budget", "unsupported divisor"):
            raise Unsupported(reason)
        # The CLI has already identified the opcode and checked profile limits.
        # A known opcode in the wrong overload can miss the binary decoder.
        if reason == "unsupported":
            raise Invalid("invalid instruction signature")
        raise Invalid(reason)
    return result["rows"]


def sample(names, dag, bindings):
    expect(type(bindings) is dict and bindings.keys() == set(names), "input bindings")
    row = []
    for x,w in zip(names, dag["inputs"], strict=True):
        v = bindings[x]
        if type(v) is str:
            v = [v] + ["0" * ((w+3)//4)] * 2
        value, zero, one = array(v, 3)
        if value != "poison":
            bits(w, value)
        row.append([value, bits(w, zero), bits(w, one)])
    return row
