"""Check a computed integer constant at its actual literal bindings."""
from candidates import prove
from catalog import Graph, bits
from fold_hooks import closed_results
from worker import call, require

OPS = {"G_" + name for name in """
    ADD SUB MUL AND OR XOR SHL LSHR ASHR SMIN SMAX UMIN UMAX
    UADDSAT SADDSAT USUBSAT SSUBSAT ZEXT
""".split()}


def statements(recipes):
    jobs = []
    for expr, shift_width in recipes:
        graph = Graph()
        output = graph.visit(expr)
        require(graph.nodes and all(op in OPS for op, _, _ in graph.nodes), "recipe opcode")
        pairs = [(output, output)]
        if shift_width is not None:
            # Shifting a defined zero checks the entire amount, even at mixed widths.
            require(type(shift_width) is int and 0 < shift_width <= 256, "shift width")
            zero = ["lit", shift_width, "0" * ((shift_width + 3) // 4)]
            pairs.append((zero, ("G_SHL", shift_width, [zero, output])))
        jobs.append(graph.dag([], ["true"], pairs))
    if jobs:
        require(all(r.get("status") == "valid" for r in call("validate", [dict(dag=d) for d in jobs])),
                "bad constant expression")
    for dag, row in zip(jobs, closed_results(jobs), strict=True):
        value = row[0][0]
        require(type(value) is int and all(a == b for a, b in row), "undefined recipe or shift")
        # Prove from a defined literal to the expression. The other direction
        # would allow a poisoned expression to refine to any literal.
        _, index, _ = dag["outputs"][0][1]
        w, = dag["nodes"][index][1]
        dag["outputs"][0][0] = ["lit", w, bits(w, value)]
        yield dag


def verify(recipes):
    jobs = list(statements(recipes))
    proofs = prove(jobs)
    require(proofs == prove(jobs), "recipe replay mismatch")
    return proofs
