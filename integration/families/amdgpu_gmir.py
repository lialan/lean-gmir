"""AMDGPU pre-ISel value models. See docs/phase211/semantic-extensions.md."""
from family import Extension, Family, TargetOperation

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
    operations=(TargetOperation("G_AMDGPU_SMIN3", 3, (16, 32), "GMIR.AMDGPUGMIR.smin3"),),
    tests=("test_amdgpu_gmir", "test_contract_v3"),
    document="docs/phase211/semantic-extensions.md",
    lemmas=("GMIR/AMDGPUGMIR.lean", "GMIR/Region.lean", "GMIR/Scalar.lean"),
)
