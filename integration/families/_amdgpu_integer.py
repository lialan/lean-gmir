"""Integer declarations of amdgpu-gmir-v1. See docs/families/amdgpu_integer.md."""
from family import TargetOperation


def scan(name, count, low):
    return TargetOperation("G_AMDGPU_" + name, 1, (), f"GMIR.AMDGPUGMIR.scan {low}",
                           signatures=((("i32",), ("i32",)), (("i32",), ("i64",))),
                           steps=((count, (0,)), ("G_ICMP:eq", (0, "zero")), ("G_SELECT", (2, "ones", 1))),
                           theorem=f"GMIR.AMDGPUGMIR.scan_steps {low}", counterexample=True, supplied=True)


# SIInstructions.td
OPERATIONS = (
    TargetOperation("G_AMDGPU_SMIN3", 3, (16, 32), "GMIR.AMDGPUGMIR.smin3",
                    steps=(("G_SMIN", (0, 1)), ("G_SMIN", (3, 2))),
                    theorem="GMIR.AMDGPUGMIR.smin3_steps", counterexample=True, supplied=True),
    *(TargetOperation("G_AMDGPU_" + name, 3, (16, 32))
      for name in ("SMAX3", "UMIN3", "UMAX3", "SMED3", "UMED3")),
    scan("FFBH_U32", "G_CTLZ", "false"),
    scan("FFBL_B32", "G_CTTZ", "true"),
    TargetOperation("G_AMDGPU_CVT_PK_I16_I32", 2, (), signatures=((("<2 x s16>",), ("i32", "i32")),
                                                                (("<2 x i16>",), ("i32", "i32")))),
    TargetOperation("G_AMDGPU_S_MUL_U64_U32", 2, (64,), gap="zero-extension proof required for both operands"),
    TargetOperation("G_AMDGPU_S_MUL_I64_I32", 2, (64,), gap="sign-extension proof required for both operands"),
    TargetOperation("G_AMDGPU_MAD_U64_U32", 3, (), signatures=((("i64", "i1"), ("i32", "i32", "i64")),)),
)


def scan_candidate(dag, layout):
    keys = {key for key, _, _ in dag.get("nodes", ())}
    return (not (layout and "scalable" in layout) and not keys.isdisjoint({"G_CTLZ", "G_CTTZ"})
            and {"G_ICMP:eq", "G_SELECT"} <= keys)


def scan_theorem(dag):
    return f"""
set_option linter.unusedSimpArgs false in
open AMDGPUGMIR in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp (disch := decide) only [Expr.eval, high_select, low_select, high_cap, low_cap, scan_zero]
    first
    | exact Refines.refl _
    | exact zero_poison_forward false _
    | exact zero_poison_forward true _
    | exact (Count.dropZeroPoison _).1
    | exact (Count.dropZeroPoison _).2
    | apply defined_mask
      simp only [rewrite, Guard.holds, Bool.and_eq_true] at hg
      exact hg
    | skip
"""
