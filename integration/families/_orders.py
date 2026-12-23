"""The strategy `orders`: comparisons whose signed and unsigned orders are equal (Phase 2.7, 27B08).

The operands have equal signs because of the flag `samesign`, or because both are zero extensions. GMIR/TruthFolds.lean has
the lemmas and the macro `orderFold`. The strategy runs after the general case split, so each statement that an earlier
strategy proves keeps its proof.
"""
OPS = {"G_ZEXT", "G_XOR", "G_SELECT", "G_TRUNC", "TRUTH", "require"}


def candidate(dag, layout):
    """Each input adds a poison case, so the statement has at most four."""
    ops = [op for op, _, _ in dag.get("nodes", ())]
    return (not (layout and "scalable" in layout) and dag["guard"] == ["true"] and 1 <= len(dag["inputs"]) <= 4
            and len(ops) <= 16 and sum(op.startswith("G_ICMP:") for op in ops) >= 2
            and all(op in OPS or op.startswith("G_ICMP:") for op in ops))


def theorem(dag):
    cases = " <;> ".join(f"cases e.read {w} {i}" for i, w in enumerate(dag["inputs"]))
    return f"""
set_option linter.all false in
open GMIR.TruthFolds in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Op.eval]
    {cases}
  all_goals orderFold
"""
