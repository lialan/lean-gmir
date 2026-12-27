"""The strategy `orders`: comparisons whose signed and unsigned orders are equal (Phase 2.7, 27B08).

The operands have equal signs because of the flag `samesign`, or because both are zero extensions. GMIR/TruthFolds.lean has
the lemmas and the macro `orderFold`. The strategy runs after the general case split, so each statement that an earlier
strategy proves keeps its proof.
"""
from family import input_cases, rewrite_intro

OPS = {"G_ZEXT", "G_XOR", "G_SELECT", "G_TRUNC", "TRUTH", "require"}


def candidate(dag, layout):
    """Each input adds a poison case, so the statement has at most four."""
    ops = [op for op, _, _ in dag.get("nodes", ())]
    return (not (layout and "scalable" in layout) and dag["guard"] == ["true"] and 1 <= len(dag["inputs"]) <= 4
            and len(ops) <= 16 and sum(op.startswith("G_ICMP:") for op in ops) >= 2
            and all(op in OPS or op.startswith("G_ICMP:") for op in ops))


def theorem(dag):
    cases = input_cases(dag)
    return f"""
set_option linter.all false in
open GMIR.TruthFolds in
{rewrite_intro(dag["outputs"])}
  all_goals
    simp only [Expr.eval, Op.eval]
    {cases}
  all_goals orderFold
"""
