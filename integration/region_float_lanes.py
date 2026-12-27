"""Floating-point operations on fixed-length vectors: one scalar operation for each lane (Phase 2.9, D1). Trusted part.

region_vector.py calls `accepts` and `emit`. Nothing here says what an operation computes. Lane `k` becomes the scalar
instruction with the key and the flags of the vector operation, on the lanes `k` of the operands. region_float.py then
reads it as each other scalar instruction, so there is one meaning, one choice site and one set of rules for a flag.

Consequences, and their sources at the model pin 37a1706d0eac1774701a0a44d9fb4fa542f56fde:

* The format of a lane is the element type of the vector. `<2 x s16>` names no format, so its lanes have none.
* Each lane that an operation computes has a choice of its own. LangRef.md, "Behavior of Floating-Point NaN values", gives
  the NaN result of one operation on scalars, and the vector operations apply the scalar operation to each element.
  A lane that is a copy (G_BUILD_VECTOR, G_SHUFFLE_VECTOR, COPY) has no site. So two copies of one result have one NaN.
* A NaN lane is a value. Only a flag or a poison operand makes a lane poison, and only that lane. No operation here
  has undefined behavior.
* MachineVerifier.cpp: G_FPEXT, G_FPTRUNC, G_FCMP, G_IS_FPCLASS and the integer conversions keep the number of lanes.
  G_SELECT permits a scalar condition. GenericOpcodes.td gives the operands that have one type.
* LangRef.md, bitcast: the bits do not change. The lanes of a floating-point vector are read as integers, then
  region_vector_ops.py divides or joins the integers as for each other vector.

A reduction (`G_VECREDUCE_F*`), an operand with `undef` and each other operation stay opaque: there is no claim.
"""
from float_arith import BINARY
from float_wide import EXTREMA, FUSED, ROUNDING
from mir import Invalid, Unsupported
import region_convert
import region_vector_types as rv
import region_vector_ops

SAME = frozenset((*ROUNDING, "G_FNEG", "G_FABS", "G_FCANONICALIZE", "G_FSQRT", "G_FADD", "G_FSUB", "G_FMUL", "G_FDIV", *FUSED, *EXTREMA))
# The verifier has a rule for the number of lanes of these.
COUNTED = frozenset(("G_FPEXT", "G_FPTRUNC", "G_FCMP", "G_IS_FPCLASS", *region_convert.KEYS))
LANEWISE = SAME | COUNTED | {"G_FCOPYSIGN"}
CHOICES = (*ROUNDING, "G_FPEXT", "G_FPTRUNC", "G_FCANONICALIZE", *BINARY, "G_FSQRT", *FUSED, *EXTREMA)
OPERANDS = {**dict.fromkeys(SAME, 2), **dict.fromkeys(COUNTED, 1), **dict.fromkeys(FUSED, 3), "G_FCMP": 2, "G_FCOPYSIGN": 2,
            **dict.fromkeys(("G_FNEG", "G_FABS", "G_FCANONICALIZE", "G_FSQRT", *ROUNDING), 1)}


def types_of(ins):
    return [*ins["defs"], *(r["type"] for r in ins["reads"])]


def lane(ty):
    """The type of a lane, or the type of a scalar."""
    return rv.lane_type(ty) if rv.shape(ty) else ty


def real(ins):
    return any(lane(t) in rv.FLOATS for t in types_of(ins))


def accepts(ins):
    """The operation belongs to this file, and its import found no other gap than an opcode or a type."""
    from families import _amdgpu_float
    if _amdgpu_float.lane_site(ins):
        return True
    op, unknowns = ins["opKey"].partition(" ")[0], (ins["effects"] or {}).get("unknowns")
    # The reader marks an operation of CHOICES as a choice, and a G_BITCAST of a scalar floating-point register with two gaps.
    allowed = [["unmodeled-opcode"], ["unmodeled-type"], *([[rv.NONDETERMINISTIC]] if op in CHOICES else []),
               *([["unmodeled-type", "unmodeled-opcode"]] if op in ("G_BITCAST", "G_UNMERGE_VALUES") else [])]
    if "undef" in ins["opKey"] or unknowns not in allowed or ins["effects"]["events"]:
        return False
    if ins["opKey"] == "G_UNMERGE_VALUES":
        return real(ins) and not ins["writes"] and not any(v for k, v in ins["effects"].items() if k != "unknowns")
    return op in LANEWISE or ins["opKey"] in ("G_SELECT", "G_BITCAST") and real(ins)


def divided(doc):
    """The function has a lane of a floating-point vector. `doc` is a result of `region_vector.lower`."""
    return any(t in rv.FLOATS for ins in doc["instrs"] if rv.computes(ins) or rv.moves(ins)
               for t in (*types_of(ins), *(w["value"]["type"] for w in ins["writes"])))


def reinterprets(ins):
    """The operation joins or divides lanes, so the result depends on the layout."""
    shapes = [rv.shape(t) for t in types_of(ins)]
    if ins["opKey"] == "G_UNMERGE_VALUES" and accepts(ins):
        return len({sizes(t)[1] for t in types_of(ins)}) > 1
    return ins["opKey"] == "G_BITCAST" and accepts(ins) and any(shapes) and shapes.count(shapes[0]) != len(shapes)


def emit(ins, known, out):
    """Append the instructions of one operation to the emitter `out`.

    Raise `Invalid` for a form that MachineVerifier rejects, and `Unsupported` for a form without a rule here.
    """
    op, types = ins["opKey"].partition(" ")[0], types_of(ins)
    if op in ("G_BITCAST", "G_UNMERGE_VALUES"):
        return bitcast(ins, known, out)

    def invalid(text):
        raise Invalid(f"{op} {text}: {rv.typed(ins)}")
    from families import _amdgpu_float
    site = _amdgpu_float.lane_site(ins)
    count = site.operands if site else OPERANDS.get(op, 3)
    if len(ins["defs"]) != 1 or len(types) != 1 + count:
        invalid("operand list")
    shapes = [rv.shape(t) for t in types]
    # A scalar condition selects one of the two vectors.
    whole = op == "G_SELECT" and shapes[1] is None
    counts = {s and s[0] for k, s in enumerate(shapes) if not (whole and k == 1)}
    if len(counts) != 1:
        if op in COUNTED | SAME | {"G_SELECT"}:
            invalid("operands need the same number of lanes")
        raise Unsupported("operand-type")
    same = types if op in SAME else types[1:] if op == "G_FCMP" else [types[0], *types[2:]] if op == "G_SELECT" else []
    if len(set(same)) > 1:
        invalid("operand types differ")
    if op == "G_SELECT" and lane(types[1]) != "i1":
        raise Unsupported("operand-type")
    n, = counts
    reads = [[r] * n if rv.shape(r["type"]) is None else known.lanes(r) for r in ins["reads"]]
    for k in range(n):
        out.lane(k, ins["opKey"], lane(types[0]), *(row[k] for row in reads), unknowns=ins["effects"]["unknowns"],
                 flags=ins["flags"])


def bitcast(ins, known, out):
    """Read each floating-point lane as an integer, change the shape, and give each result lane its format."""
    op, defs = ins["opKey"], ins["defs"]
    split = op == "G_UNMERGE_VALUES"
    if len(ins["reads"]) != 1 or len(set(defs)) != 1 or (len(defs) > 1) != split:
        raise Invalid(f"{op} operand list: {rv.typed(ins)}")
    to, source = defs[0], ins["reads"][0]
    if ins["flags"]:
        raise Unsupported("unmodeled-flag")
    if not split and to == source["type"]:
        raise Invalid(f"G_BITCAST must change the type: {rv.typed(ins)}")
    (m, w), (n, v) = sizes(to), sizes(source["type"])
    # MachineVerifier checks homogeneous results and matching vector elements.
    # Flatten the results in definition order, as in region_vector.Values.
    if split and rv.shape(to) and (not rv.shape(source["type"]) or lane(to) != lane(source["type"])):
        raise Invalid(f"{op} element types: {rv.typed(ins)}")
    m *= len(defs)
    if m * w != n * v:
        raise Invalid(f"{op} sizes must match: {rv.typed(ins)}")
    lanes = known.lanes(source) if rv.shape(source["type"]) else [source]
    result = lane(to)

    def final(k, key, *reads, unknowns=None):
        if split or rv.shape(to):
            return out.lane(k, key, result, *reads, unknowns=unknowns)
        return out.add(ins["id"], key, result, reads, unknowns)

    def cast(k, x):
        return final(k, "G_BITCAST", x, unknowns=["unmodeled-type"])
    if (m, w) == (n, v):
        for k, x in enumerate(lanes):
            if result == x["type"]:
                final(k, "COPY", x)
            else:
                cast(k, x)
        return
    if lane(source["type"]) in rv.FLOATS:
        lanes = [out.add(f"{ins['id']}:b{k}", "G_BITCAST", f"i{v}", [x], ["unmodeled-type"]) for k, x in enumerate(lanes)]
    if result not in rv.FLOATS:
        return region_vector_ops.regroup(out, known, lanes, v, w, m, final)
    region_vector_ops.regroup(out, known, lanes, v, w, m,
                              lambda k, key, *reads: cast(k, out.aux(f"j{k}", key, f"i{w}", *reads)))


def sizes(ty):
    """(number of lanes, width of a lane). A scalar is one lane."""
    if rv.shape(ty):
        return rv.shape(ty)
    w = int(ty.lstrip("bf")) if ty in rv.FLOATS else rv.scalar(ty)
    if w is None:
        raise Unsupported("unmodeled-type")
    return 1, w


def literals(graph, found):
    """Carry exact bits through a literal bitcast or a constructed lane.

    Only a direct COPY of an earlier literal in this block qualifies. In
    particular never duplicate a conversion, a NaN choice or a flag.
    """
    by_id = {i["id"]: i for i in graph["instrs"]}
    for block in graph["blocks"]:
        constants, integers = {}, {}
        for name in block["instrs"]:
            ins = by_id[name]
            if ins["opKey"] == "const":
                (constants if name in found else integers)[name + "#0"] = ins
            elif name in found and found[name][0] == "G_BITCAST" and ins["opKey"] == "COPY":
                source = integers.get(ins["reads"][0].get("def"))
                if source and source["defs"] == ins["defs"]:
                    by_id[name] = constants[name + "#0"] = dict(ins, opKey="const", reads=source["reads"])
            elif ":" in name and ins["opKey"] == "COPY" and not ins["flags"] and not ins["writes"] and not ins["effects"]:
                source = constants.get(ins["reads"][0].get("def"))
                if source and source["defs"] == ins["defs"]:
                    by_id[name] = constants[name + "#0"] = dict(ins, opKey="const", reads=source["reads"], valueIdentity="structural")
    return dict(graph, instrs=[by_id[i["id"]] for i in graph["instrs"]])
