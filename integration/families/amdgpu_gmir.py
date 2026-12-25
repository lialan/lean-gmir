"""AMDGPU pre-ISel value models. See docs/phase211/semantic-extensions.md."""
from family import Extension, Family, TargetOperation


def project(graph, source):
    """Keep unsupported instructions in the graph so equal programs remain comparable."""
    from float_boundary import operation

    for ins in graph["instrs"]:
        name = operation(ins["opKey"])
        if name in ("G_AMDGPU_FMED3", "G_AMDGPU_CLAMP", "G_AMDGPU_FMIN3", "G_AMDGPU_FMAX3",
                    "G_AMDGPU_FMINIMUM3", "G_AMDGPU_FMAXIMUM3"):
            reason = "missing target floating-point mode model"
        elif name in ("G_AMDGPU_READANYLANE", "llvm.amdgcn.ballot"):
            reason = "missing wave execution state model"
        elif name.startswith("G_AMDGPU_BUFFER_LOAD"):
            reason = "missing execution and buffer memory model"
        elif name in ("G_AMDGPU_UMIN3", "G_AMDGPU_SMAX3", "G_AMDGPU_UMAX3", "G_AMDGPU_SMED3", "G_AMDGPU_UMED3",
                      "G_AMDGPU_FFBH_U32", "G_AMDGPU_FFBL_B32", "G_AMDGPU_S_MUL_U64_U32", "G_AMDGPU_S_MUL_I64_I32"):
            reason = "no enabled extension for this operation"
        else:
            continue
        # Retain every original gap and event, including buffer memory ordering.
        ins["effects"]["unknowns"].insert(0, f"target-model: {name}: {reason}")
    return graph


FAMILY = Family(
    name="amdgpu_gmir",
    extension=Extension(
        name="amdgpu-gmir-v1",
        version=1,
        prefix="G_AMDGPU_",
        architectures=("amdgcn",),
        stages=("gmir",),
        cpus=("gfx1250",),
        wave=32,
        features=("+wavefrontsize32",),
        capabilities=("execute", "parse", "prove-local"),
        assumptions=("bits-or-poison", "instruction-choice", "single-wave"),
        replay_dependencies=("original-mir", "target-profile", "model-pin", "checked-interpretation"),
    ),
    # SIInstructions.td and AMDGPURegBankCombiner.cpp. gfx1250 has hasMin3Max3_16.
    operations=(TargetOperation("G_AMDGPU_SMIN3", 3, (16, 32), "GMIR.AMDGPUGMIR.smin3",
                                steps=(("G_SMIN", (0, 1)), ("G_SMIN", (3, 2))),
                                theorem="GMIR.AMDGPUGMIR.smin3_steps", counterexample=True),),
    project=project,
    tests=("test_amdgpu_gmir", "test_contract_v3", "test_smin3_expansion", "test_extension_reuse"),
    document="docs/phase211/semantic-extensions.md",
    lemmas=("GMIR/AMDGPUGMIR.lean", "GMIR/PureExpansion.lean", "GMIR/Program.lean",
            "GMIR/Region.lean", "GMIR/Scalar.lean", "GMIR/VectorLanes.lean"),
)
