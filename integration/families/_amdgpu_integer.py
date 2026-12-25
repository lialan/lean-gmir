"""Integer declarations of amdgpu-gmir-v1. See docs/families/amdgpu_integer.md."""
from family import TargetOperation


def scan(name, count, low):
    return TargetOperation("G_AMDGPU_" + name, 1, (), f"GMIR.AMDGPUGMIR.scan {low}",
                           signatures=((("i32",), ("i32",)), (("i32",), ("i64",))),
                           steps=((count, (0,)), ("G_ICMP:eq", (0, "zero")), ("G_SELECT", (2, "ones", 1))),
                           theorem=f"GMIR.AMDGPUGMIR.scan_steps {low}", counterexample=True, supplied=True)


def median(order):
    signed = "true" if order == "S" else "false"
    low, high = f"G_{order}MIN", f"G_{order}MAX"
    return TargetOperation(f"G_AMDGPU_{order}MED3", 3, (16, 32), f"GMIR.AMDGPUGMIR.median {signed}",
                           steps=((low, (0, 1)), (high, (0, 1)), (low, (4, 2)), (high, (3, 5))),
                           theorem=f"GMIR.AMDGPUGMIR.median_steps {signed}", counterexample=True, supplied=True)


# SIInstructions.td
OPERATIONS = (
    TargetOperation("G_AMDGPU_SMIN3", 3, (16, 32), "GMIR.AMDGPUGMIR.smin3",
                    steps=(("G_SMIN", (0, 1)), ("G_SMIN", (3, 2))),
                    theorem="GMIR.AMDGPUGMIR.smin3_steps", counterexample=True, supplied=True),
    *(TargetOperation("G_AMDGPU_" + name, 3, (16, 32))
      for name in ("SMAX3", "UMIN3", "UMAX3")),
    median("S"), median("U"),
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


def median_candidate(dag, layout):
    keys = [key for key, _, _ in dag.get("nodes", ())]
    return not (layout and "scalable" in layout) and any(
        keys.count(f"G_{order}MIN") >= 2 and keys.count(f"G_{order}MAX") >= 2 for order in "SU")


def median_theorem(dag):
    """Only closed MIR bounds can discharge the signed or unsigned comparison."""
    return f"""
set_option linter.unusedSimpArgs false in
open AMDGPUGMIR in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, smed_network, umed_network]
    try simp (disch := decide) only [smed_clamp, umed_clamp]
    first
    | exact Refines.refl _
    | exact refineEq (median_swap _ _ _ _).1
    | exact refineEq (median_swap _ _ _ _).2
    | exact refineEq (median_reverse _ _ _ _)
    | skip
"""
