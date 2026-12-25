"""Unsigned byte conversions of amdgpu-gmir-v1. See docs/families/amdgpu_ubyte.md."""
from family import TargetOperation

# applyCvtF32UByteN preserves the conversion's f32 destination on extended LLTs.
OPERATIONS = tuple(
    TargetOperation(f"G_AMDGPU_CVT_F32_UBYTE{k}", 1, (), f"GMIR.AMDGPUGMIR.ubyte {k}",
                    signatures=((("i32",), ("i32",)), (("f32",), ("i32",))),
                    steps=(("G_LSHR", (0, str(8 * k))), ("G_AND", (1, "255")), ("G_UITOFP", (2,))),
                    theorem=f"GMIR.AMDGPUGMIR.ubyte_steps {k}", counterexample=True, supplied=True)
    for k in range(4))


def candidate(dag, layout):
    keys = {key for key, _, _ in dag.get("nodes", ())}
    return not (layout and "scalable" in layout) and {"G_UITOFP", "G_AND", "G_LSHR"} <= keys


def theorem(dag):
    return f"""
set_option linter.unusedSimpArgs false in
open AMDGPUGMIR in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [rewrite, Guard.holds, Bool.and_eq_true] at hg
    simp (disch := first | decide | exact hg | grind) only
      [Expr.eval, shift_zero, mask_twice, high_mask, disjoint_choice]
    first
    | exact Refines.refl _
    | apply defined_mask
      grind
    | skip
"""
