"""Check a computed integer constant at its actual literal bindings."""
from candidates import prove
from catalog import Graph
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
        jobs.append(dict(dag=graph.dag([], ["true"], pairs), samples=[[]]))
    for job, reply in zip(jobs, call("evalBatch", jobs), strict=True):
        require("rows" in reply, "bad constant expression")
        row, = reply["rows"]
        value = row["outputs"][0][0]
        require(value != "poison" and row["refines"], "undefined recipe or shift")
        dag = job["dag"]
        # Prove from a defined literal to the expression. The other direction
        # would allow a poisoned expression to refine to any literal.
        _, index, _ = dag["outputs"][0][1]
        w, = dag["nodes"][index][1]
        dag["outputs"][0][0] = ["lit", w, value]
        yield dag


def verify(recipes):
    jobs = list(statements(recipes))
    proofs = prove(jobs)
    require(proofs == prove(jobs), "recipe replay mismatch")
    return proofs
