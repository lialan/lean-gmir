"""Checked straight-line expansion of a pure, scalar, single-result target operation.

Indices refer to the original reads followed by temporary definitions. The value
side of the Lean obligation always uses the original reads, independently of the
recipe. The code side uses the instructions actually returned to the planner.
"""


def instructions(ins, op, binding, source=None):
    import families
    from mir import Unsupported
    from region_graph import check_operands, effects, hexbits
    from traps import DIVISIONS

    if not (op.steps or op.fp_site or op.context) or not op.theorem:
        raise Unsupported(f"{op.name}: missing-semantic-justification")
    if (ins["flags"] or ins["writes"] or ins["effects"] != effects(unknowns=["missing-semantic-justification"])
            or ins["valueIdentity"] != "unique" or op.implicit or op.effects != ("read-operands", "write-result")):
        raise Unsupported(f"{op.name}: unmodeled flag or effect")
    if op.context:
        from . import _amdgpu_intrinsics
        return _amdgpu_intrinsics.application(ins, op, binding, source)
    if op.fp_site:
        from . import _amdgpu_float
        return _amdgpu_float.application(ins, op, source)
    reads = list(ins["reads"])
    if (len(ins["defs"]) != 1 or any("def" not in r for r in reads)
            or not op.accepts(ins["defs"], [r["type"] for r in reads])):
        raise Unsupported(f"{op.name}: unsupported operand shape")
    literals = {key: dict(type=ty, imm=hexbits(value, ty)) for key, value, ty in (
        ("zero", 0, reads[0]["type"]), ("ones", -1, ins["defs"][0]))}
    rows = []
    for k, (key, slots) in enumerate(op.steps):
        decl, _ = families.split(key)
        # The target theorem fixes binary32 for this derived step. Original MIR
        # conversions still go through the floating-point family and its format checks.
        binary32 = key == "G_UITOFP" and ins["defs"] == ["i32"]
        if not ((families.modeled(key) or binary32) and families.exact(key) and decl.lean and decl.stable
                and not (decl.copy or decl.name in DIVISIONS or decl.outs or decl.rounding or decl.literals)):
            raise Unsupported(f"{op.name}: no pure generic step for {key}")
        for i in slots:
            if type(i) is str and i.isdecimal():
                ty = ins["defs"][0]
                literals[i] = dict(type=ty, imm=hexbits(int(i), ty))
        operands = [reads[i] if type(i) is int else literals[i] for i in slots]
        defs = ["i1"] if decl.name == "G_ICMP" else ins["defs"]
        check_operands(key, defs, [r["type"] for r in operands])
        name = ins["id"] if k == len(op.steps) - 1 else f"{ins['id']}.{op.name}.{binding}.{k}"
        rows.append(dict(ins, id=name, opKey=key, defs=defs, reads=operands, valueIdentity="structural", effects=None))
        reads.append({"def": name + "#0", "type": defs[0]})
    if rows[-1]["defs"] != ins["defs"]:
        raise Unsupported(f"{op.name}: wrong expansion result type")
    return rows, None


def obligation(ins, op, rows, names, modes=None):
    if op.fp_site:
        from . import _amdgpu_float
        return _amdgpu_float.obligation(ins, op, rows, names, modes)

    import proof
    from region_program import lean_inst, location, width

    w = width(ins["defs"][0])
    inputs = [names[r["def"]] for r in ins["reads"]]
    outputs = [names[row["id"] + "#0"] for row in rows]
    code = []
    for row, dst in zip(rows, outputs, strict=True):
        v = width(row["defs"][0])
        args = [("in", names[r["def"]], width(r["type"])) if "def" in r else
                ("in", location(r["loc"]), width(r["type"])) if "loc" in r else
                ("lit", width(r["type"]), r["imm"]) for r in row["reads"]]
        expr = args[0] if row["opKey"] in ("COPY", "const") else ("op", row["opKey"], v, args)
        code.append(lean_inst((v, dst, expr)))
    if op.context:
        from . import _amdgpu_intrinsics
        return _amdgpu_intrinsics.obligation(op, outputs, code, modes)
    iw = width(ins["reads"][0]["type"])
    reads = " ".join(f"(s {iw} {i})" for i in inputs)
    actuals = " ".join(map(str, [iw, *inputs, *outputs]))
    kind, temps = "PureExpansion", outputs[:-1]
    if op.signatures:
        kind = "AMDGPUGMIR.TypedExpansion"
        temps = [(width(r["defs"][0]), i) for r, i in zip(rows[:-1], outputs[:-1], strict=True)]
    return f"""import GMIR
open GMIR
theorem verified : {kind} "{ins['opKey']}" {w} {outputs[-1]} {temps}
    (fun s => {op.lean} {reads}) [{', '.join(code)}] :=
  {op.theorem} {actuals} (by decide) (by decide)
""" + proof.AUDIT


def checked(graph, function, extensions, compiler, source=None):
    """Release the graph only after checking every original application, also in strict replay."""
    import families
    import float_env
    import region_vector
    import proof
    from mir import Unsupported
    from region_core.canon import digest
    from region_program import numbering

    models = {key: model for model in extensions for key in model["operations"]}
    # Count applications from the original MIR, independently of the emitted lane sites.
    original = {}
    for line, item in enumerate(function["body"]):
        key = families.original_opcode(item)
        if key not in models:
            continue
        slots = [None]
        if families.target_operation(key).fp_site:
            dest, = item["defs"]
            if shape := region_vector.shape(function["registers"][dest]["type"]):
                slots = range(shape[0])
        for slot in slots:
            original[line, "" if slot is None else f":{slot}"] = key
    if not original:
        raise Unsupported("missing original target operation during expansion")
    made, applications = {}, []
    for ins in graph["instrs"]:
        key = ins["opKey"]
        if key not in models:
            made[ins["id"]] = [ins]
            continue
        line = ins["origin"]["line"]
        suffix = ins["id"].removeprefix(region_vector.owner(ins["id"]))
        if original.pop((line, suffix), None) != key:
            raise Unsupported(f"{key}: missing original target instruction")
        op = families.target_operation(key)
        binding = digest(dict(extension=models[key], profile=graph["profileRef"], compiler=compiler,
                              opcode=key, defs=ins["defs"], reads=ins["reads"]))
        try:
            rows, modes = instructions(ins, op, binding, source)
        except float_env.Gap as exc:
            # A mode gap preserves the original instruction and every effect.
            gap = f"target-model: {op.name}: {exc}"
            effect = dict(ins["effects"], unknowns=[gap, *ins["effects"]["unknowns"]])
            made[ins["id"]] = [dict(ins, effects=effect)]
            continue
        made[ins["id"]] = rows
        applications.append((ins, op, rows, modes))
    if original:
        raise Unsupported("missing original target operation during expansion")
    instrs = [row for rows in made.values() for row in rows]
    blocks = [dict(b, instrs=[row["id"] for i in b["instrs"] for row in made[i]]) for b in graph["blocks"]]
    names, _ = numbering(instrs)
    if not applications:
        return dict(graph, instrs=instrs, blocks=blocks), set()
    # Strict replay audits the library even when there are no certificates.
    # No proof cache or search participates in this prerequisite.
    try:
        audits = proof.elaborate([obligation(ins, op, rows, names, modes) for ins, op, rows, modes in applications], replaying=True)
    except proof.Rejected as exc:
        raise Unsupported(f"rejected target expansion: {exc}") from exc
    return dict(graph, instrs=instrs, blocks=blocks), {a for audit in audits for a in audit}
