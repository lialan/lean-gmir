"""The strategy `scalars`: the folds of GMIR/ScalarFolds.lean for small local statements (Phase 2.7, 27B01 and 27B04).

It runs after the general case split, so each statement that an earlier strategy proves keeps its proof.
"""
OPS = {"G_" + op for op in """ADD SUB AND OR XOR ABS SMIN SMAX UMIN UMAX SELECT ZEXT SEXT TRUNC SHL LSHR ASHR
ROTL ROTR FSHL FSHR CTPOP CTLZ CTTZ BITREVERSE BSWAP MUL SMULH UADDSAT SADDSAT USUBSAT SSUBSAT MERGE_VALUES""".split()}
PARTS = "G_EXTRACT:", "G_INSERT:"


def candidate(dag, layout):
    """Each input adds a poison case, so the statement has at most three."""
    return (not (layout and "scalable" in layout) and dag["guard"] == ["true"] and 1 <= len(dag["inputs"]) <= 3
            and 1 <= len(dag["nodes"]) <= 8
            and all(op in OPS or op.startswith(("G_ICMP:", *PARTS)) for op, _, _ in dag["nodes"]))


def theorem(dag):
    parts = any(op.startswith(PARTS) for op, _, _ in dag["nodes"])
    cases = " <;> ".join(f"cases e.read {w} {i}" for i, w in enumerate(dag["inputs"]))
    return f"""
set_option linter.all false in
set_option maxHeartbeats 1000000 in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Op.eval, Pieces.eval]
    {cases}
  all_goals {"insertFold" if parts else "scalarFold"}
"""
