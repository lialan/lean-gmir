"""The proof attempt for a statement with G_FCMP, G_IS_FPCLASS, G_FCOPYSIGN or a value flag. Lean can reject it.

The tactics are in GMIR/FPFold.lean. No fact comes from the name or the origin of a case.
"""
OPERATIONS = ("G_FCMP", "G_IS_FPCLASS", "G_FCOPYSIGN")
# `nneg` has a sign test and no class test. "require" is the guard of a value flag (integration/float_flags.py).
SIGNED = {"G_UITOFP", "G_ICMP", "require"}


def candidate(dag, layout):
    """Each input adds a poison case, and each relation or class adds a split."""
    keys = [op.partition(":")[0] for op, _, _ in dag["nodes"]]
    return (not (layout and "scalable" in layout) and dag["guard"] == ["true"] and 1 <= len(dag["inputs"]) <= 4
            and (any(k in OPERATIONS for k in keys) or SIGNED <= set(keys)) and len(keys) <= 24)


def theorem(dag):
    cases = " <;> ".join(f"cases e.read {w} {i}" for i, w in enumerate(dag["inputs"]))
    return f"""
set_option linter.all false in
open GMIR.FPFold in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Op.eval]
    try simp only [clean_def]
    {cases}
  all_goals first
    | exact True.intro
    | (simp only [FPBits.compare, FPBits.classify, FPBits.signOp, FPBits.copySign, strict, band, bor, bxor,
        compareVal, choose, resizeVal, shift, Refines]; done)
    | (simp only [FPBits.compare, FPBits.classify, FPBits.signOp, FPBits.copySign, strict, band, bor, bxor,
        compareVal, convert, clean_poison, choose_poison, resizeVal, shift, Refines]; done)
    | fpFold
"""
