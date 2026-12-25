"""AMDGPU pre-ISel value models. See docs/phase211/semantic-extensions.md."""
from family import Extension, Family, Strategy
from . import _amdgpu_float, _amdgpu_integer, _amdgpu_intrinsics, _amdgpu_ubyte


def project(graph, source):
    """Keep unsupported instructions in the graph so equal programs remain comparable."""
    from float_boundary import operation

    for ins in graph["instrs"]:
        name = operation(ins["opKey"])
        if name in ("G_AMDGPU_FMIN3", "G_AMDGPU_FMAX3",
                    "G_AMDGPU_FMINIMUM3", "G_AMDGPU_FMAXIMUM3"):
            reason = "missing target floating-point mode model"
        elif name in ("G_AMDGPU_READANYLANE", "llvm.amdgcn.ballot"):
            reason = "missing wave execution state model"
        elif name.startswith("G_AMDGPU_BUFFER_LOAD"):
            reason = "missing execution and buffer memory model"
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
    operations=_amdgpu_integer.OPERATIONS + _amdgpu_ubyte.OPERATIONS + _amdgpu_float.OPERATIONS + _amdgpu_intrinsics.OPERATIONS,
    project=project,
    pair=_amdgpu_intrinsics.pair,
    strategies=(Strategy("bitScan", 30, _amdgpu_integer.scan_candidate, _amdgpu_integer.scan_theorem),
                Strategy("intMedian", 30, _amdgpu_integer.median_candidate, _amdgpu_integer.median_theorem),
                Strategy("unsignedByte", 30, _amdgpu_ubyte.candidate, _amdgpu_ubyte.theorem)),
    tests=("test_amdgpu_gmir", "test_contract_v3", "test_smin3_expansion", "test_extension_reuse",
           "test_amdgpu_integer", "test_amdgpu_scan", "test_amdgpu_med3", "test_amdgpu_ubyte",
           "test_preisel_intrinsics"),
    document="docs/families/amdgpu_integer.md",
    lemmas=("GMIR/AMDGPUIntrinsics.lean", "GMIR/Machine/State.lean", "GMIR/Machine/SemanticProfile.lean",
            "GMIR/AMDGPUGMIR.lean", "GMIR/AMDGPUScan.lean", "GMIR/AMDGPUMed3.lean", "GMIR/AMDGPUUByte.lean",
            "GMIR/Conversion.lean", "GMIR/FPInteger.lean", "GMIR/BitOps.lean",
            "GMIR/PureExpansion.lean", "GMIR/Program.lean", "GMIR/Region.lean", "GMIR/Scalar.lean", "GMIR/VectorLanes.lean",
            "GMIR/AMDGPUFloat.lean", "GMIR/FPIntegral.lean", "GMIR/FPWide.lean", "GMIR/FPWideRules.lean",
            "GMIR/FPProgram.lean", "GMIR/FPSemantics.lean", "GMIR/FPExtreme.lean", "GMIR/FPMode.lean"),
)
