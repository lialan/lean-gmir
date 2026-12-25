"""Checked straight-line expansion of a pure, scalar, single-result target operation.

Indices refer to the original reads followed by temporary definitions. The value
side of the Lean obligation always uses the original reads, independently of the
recipe. The code side uses the instructions actually returned to the planner.
"""


def instructions(ins, op, binding):
    import families
    from mir import Unsupported
    from region_graph import check_operands, effects
    from traps import DIVISIONS

    if not op.steps or not op.theorem:
        raise Unsupported(f"{op.name}: missing-semantic-justification")
    if (ins["flags"] or ins["writes"] or ins["effects"] != effects(unknowns=["missing-semantic-justification"])
            or ins["valueIdentity"] != "unique" or op.implicit or op.effects != ("read-operands", "write-result")):
        raise Unsupported(f"{op.name}: unmodeled flag or effect")
    reads = list(ins["reads"])
    if (len(reads) != op.operands or len(ins["defs"]) != 1 or ins["defs"][0] not in {f"i{w}" for w in op.widths}
            or any("def" not in r or r["type"] != ins["defs"][0] for r in reads)):
        raise Unsupported(f"{op.name}: unsupported operand shape")
    rows = []
    for k, (key, slots) in enumerate(op.steps):
        decl, _ = families.split(key)
        if not (families.modeled(key) and families.exact(key) and decl.lean and decl.stable
                and not (decl.copy or decl.name in DIVISIONS or decl.outs or decl.rounding or decl.literals)):
            raise Unsupported(f"{op.name}: no pure generic step for {key}")
        operands = [reads[i] for i in slots]
        check_operands(key, ins["defs"], [r["type"] for r in operands])
        name = ins["id"] if k == len(op.steps) - 1 else f"{ins['id']}.{op.name}.{binding}.{k}"
        rows.append(dict(ins, id=name, opKey=key, reads=operands, valueIdentity="structural", effects=None))
        reads.append({"def": name + "#0", "type": ins["defs"][0]})
    return rows


def obligation(ins, op, rows, names):
    import proof
    from region_program import lean_inst, width

    w = width(ins["defs"][0])
    inputs = [names[r["def"]] for r in ins["reads"]]
    outputs = [names[row["id"] + "#0"] for row in rows]
    code = []
    for row, dst in zip(rows, outputs, strict=True):
        args = [("in", names[r["def"]], width(r["type"])) for r in row["reads"]]
        code.append(lean_inst((w, dst, ("op", row["opKey"], w, args))))
    reads = " ".join(f"(s {w} {i})" for i in inputs)
    actuals = " ".join(map(str, [w, *inputs, *outputs]))
    return f"""import GMIR
open GMIR
theorem verified : PureExpansion "{ins['opKey']}" {w} {outputs[-1]} {outputs[:-1]}
    (fun s => {op.lean} {reads}) [{', '.join(code)}] :=
  {op.theorem} {actuals} (by decide) (by decide)
""" + proof.AUDIT


def checked(graph, function, extensions, compiler):
    """Release the graph only after checking every original application, also in strict replay."""
    import families
    import proof
    from mir import Unsupported
    from region_core.canon import digest
    from region_program import numbering

    models = {key: model for model in extensions for key in model["operations"]}
    original = {k: item["opcode"] for k, item in enumerate(function["body"]) if item.get("opcode") in models}
    made, applications = {}, []
    for ins in graph["instrs"]:
        key = ins["opKey"]
        if key not in models:
            made[ins["id"]] = [ins]
            continue
        if original.pop(ins["origin"]["line"], None) != key:
            raise Unsupported(f"{key}: missing original target instruction")
        op = families.target_operation(key)
        binding = digest(dict(extension=models[key], profile=graph["profileRef"], compiler=compiler,
                              opcode=key, defs=ins["defs"], reads=ins["reads"]))
        rows = instructions(ins, op, binding)
        made[ins["id"]] = rows
        applications.append((ins, op, rows))
    if original or not applications:
        raise Unsupported("missing original target operation during expansion")
    instrs = [row for rows in made.values() for row in rows]
    blocks = [dict(b, instrs=[row["id"] for i in b["instrs"] for row in made[i]]) for b in graph["blocks"]]
    names, _ = numbering(instrs)
    # Strict replay audits the library even when there are no certificates.
    # No proof cache or search participates in this prerequisite.
    try:
        audits = proof.elaborate([obligation(*app, names) for app in applications], replaying=True)
    except proof.Rejected as exc:
        raise Unsupported(f"rejected target expansion: {exc}") from exc
    return dict(graph, instrs=instrs, blocks=blocks), {a for audit in audits for a in audit}
