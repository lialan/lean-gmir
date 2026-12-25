"""Direct, mode-checked floating-point applications of amdgpu-gmir-v1."""
from family import TargetOperation

OPERATIONS = tuple(
    TargetOperation("G_AMDGPU_" + opcode, n, (), "." + value,
                    signatures=tuple(((ty,), (ty,) * n) for ty in types),
                    fp_site=True, theorem="GMIR.AMDGPUFloat.checked", counterexample=True, supplied=True)
    for opcode, value, n, types in (("FMED3", "med3", 3, ("f16", "f32")), ("CLAMP", "clamp", 1, ("f16", "f32", "f64")))
)


def application(ins, op, source):
    import float_env
    import region_float
    from mir import Unsupported

    ty = ins["origin"]["types"][0]
    f = region_float.FORMATS[ty]
    if not op.accepts([ty], [ty] * len(ins["reads"])) or ins["defs"] != [f"i{f.width}"] or any(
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
    f = region_float.FORMATS[ins["origin"]["types"][0]]
    args = " ".join([op.lean, *map(region_float.MODES.__getitem__, modes), f.lean,
                     *map(str, [names[ins["id"] + "#0"], *operands(ins)])])
    return f"""import GMIR
open GMIR
theorem verified : AMDGPUFloat.Application "{ins['opKey']}" {args} ({code}) :=
  {op.theorem} {args}
""" + proof.AUDIT
