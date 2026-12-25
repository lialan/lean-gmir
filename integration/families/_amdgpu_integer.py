"""Integer declarations of amdgpu-gmir-v1. See docs/families/amdgpu_integer.md."""
from family import TargetOperation

# SIInstructions.td. Only the existing signed minimum has a checked implementation.
OPERATIONS = (
    TargetOperation("G_AMDGPU_SMIN3", 3, (16, 32), "GMIR.AMDGPUGMIR.smin3",
                    steps=(("G_SMIN", (0, 1)), ("G_SMIN", (3, 2))),
                    theorem="GMIR.AMDGPUGMIR.smin3_steps", counterexample=True, supplied=True),
    *(TargetOperation("G_AMDGPU_" + name, 3, (16, 32))
      for name in ("SMAX3", "UMIN3", "UMAX3", "SMED3", "UMED3")),
    *(TargetOperation("G_AMDGPU_" + name, 1, (), signatures=((("i32",), ("i32",)), (("i32",), ("i64",))))
      for name in ("FFBH_U32", "FFBL_B32")),
    TargetOperation("G_AMDGPU_CVT_PK_I16_I32", 2, (), signatures=((("<2 x s16>",), ("i32", "i32")),
                                                                (("<2 x i16>",), ("i32", "i32")))),
    TargetOperation("G_AMDGPU_S_MUL_U64_U32", 2, (64,), gap="zero-extension proof required for both operands"),
    TargetOperation("G_AMDGPU_S_MUL_I64_I32", 2, (64,), gap="sign-extension proof required for both operands"),
    TargetOperation("G_AMDGPU_MAD_U64_U32", 3, (), signatures=((("i64", "i1"), ("i32", "i32", "i64")),)),
)
