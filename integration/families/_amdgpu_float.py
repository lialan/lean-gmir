"""Direct, mode-checked floating-point applications of amdgpu-gmir-v1."""
from family import TargetOperation

OPERATIONS = tuple(
    TargetOperation("G_AMDGPU_" + opcode, n, (), "." + value,
                    signatures=tuple(((ty,), (ty,) * n) for ty in types),
                    fp_site=True, theorem="GMIR.AMDGPUFloat.checked", counterexample=True, supplied=True)
    for opcode, value, n, types in (("FMED3", "med3", 3, ("f16", "f32")),
                                   ("CLAMP", "clamp", 1, ("f16", "f32", "f64", "<2 x f16>")))
)


def lane_site(ins):
    """Only an already signature-checked target site can be divided into applications."""
    import families
    op = families.target_operation(ins["opKey"])
    if (op and op.fp_site and not ins["flags"] and not ins["writes"]
            and op.accepts(ins["defs"], [r["type"] for r in ins["reads"]])
            and (ins["effects"] or {}).get("unknowns") == ["missing-semantic-justification"]
            and not any(v for k, v in ins["effects"].items() if k != "unknowns")):
        return op


def element(ins):
    from region_float_lanes import lane
    from mir import Unsupported
    if not ins["origin"]["types"]:
        raise Unsupported("fp-format-unknown: missing target result type")
    return lane(ins["origin"]["types"][0])


def application(ins, op, source):
    import float_env
    import region_float
    from mir import Unsupported

    ty = element(ins)
    f = region_float.FORMATS.get(ty)
    if not f or not op.accepts([ty], [ty] * len(ins["reads"])) or ins["defs"] != [f"i{f.width}"] or any(
            "def" not in r or r["type"] != ins["defs"][0] for r in ins["reads"]):
        raise Unsupported(f"{op.name}: unsupported operand shape")
    modes = float_env.read(source.text, source.function, target=True)
    pair = float_env.site_modes(modes, ty, key=op.name)
    if "positivezero" in pair:
        raise float_env.Gap("fp-environment: target flush requires preservesign")
    return [region_float.with_choice(ins, region_float.site_key(op.name, [f], pair))], (pair or ("ieee", "ieee"))


def obligation(ins, op, rows, names, modes):
    import proof
    import region_float

    row, = rows
    head, _ = region_float.conversion(row)
    dst = names[row["id"] + "#0"]

    def operands(record):
        regs = [names[r["def"]] for r in record["reads"]]
        return regs + [regs[-1]] * (3 - len(regs))

    code = region_float.lean_fp((*head, dst, *operands(row)))
    f = region_float.FORMATS[element(ins)]
    args = " ".join([op.lean, *map(region_float.MODES.__getitem__, modes), f.lean,
                     *map(str, [names[ins["id"] + "#0"], *operands(ins)])])
    return f"""import GMIR
open GMIR
theorem verified : AMDGPUFloat.Application "{ins['opKey']}" {args} ({code}) :=
  {op.theorem} {args}
""" + proof.AUDIT
