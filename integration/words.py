"""Generate kernel-checked proofs about wide integers that are split into words (27B14).

The statements have merges, unmerges and carry chains, as LegalizerHelper::narrowScalarAddSub makes them. The lemmas
and the macro `wordFold` are in GMIR/WordFolds.lean. This file selects the statements and writes the poison cases.
"""
import pairs

OPS = {"G_ADD", "G_SUB", "G_MUL", "G_UMULH", "G_TRUNC", "G_ZEXT", "G_MERGE_VALUES", "G_UNMERGE_VALUES", "G_UADDO",
       "G_USUBO", "G_UADDE", "G_USUBE"}
SPLITS = {"G_MERGE_VALUES", "G_UNMERGE_VALUES"}


def candidate(dag, layout):
    if layout and (layout.keys() != {"inputs", "outputs"} or any(n != 1 for _, n, _ in layout["inputs"])
                   or any(n != 1 for n, _ in layout["outputs"])):
        return False
    ops = pairs.ops_of(dag)
    # The per-bit proof of a merge with many pieces needs much more time than its linear equation.
    many = any(op == "G_UNMERGE_VALUES" and len(widths) > 8 for op, widths, _ in dag.get("nodes", ()))
    return ("model" not in dag and "freeze" not in dag and dag["guard"] == ["true"] and bool(ops & SPLITS)
            and (many or bool(ops & {"G_ADD", "G_SUB", "G_MUL", "G_UADDO", "G_USUBO", "G_UADDE", "G_USUBE"}))
            and 1 <= len(dag["inputs"]) <= 6 and len(dag["nodes"]) <= 48
            and all(op in OPS or op in ("G_ICMP:eq", "G_ICMP:ne") for op in ops))


def theorem(dag):
    cases = " <;> ".join(f"cases e.read {w} {i}" for i, w in enumerate(dag["inputs"]))
    return f"""
set_option linter.all false in
open GMIR.WordFolds in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Pieces.eval, Op.eval, Overflow.eval]
    {cases}
  all_goals wordFold
"""
