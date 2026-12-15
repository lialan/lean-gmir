"""Exhaustive predecessor projections of unguarded scalar girs PHI expressions."""
from itertools import product
from math import prod

from candidates import proof_identity, prove
from catalog import Graph, literal
from worker import canonical, require


def projections(widths, predecessors, source, target):
    """Bind each edge variable to ordered predecessor names, never to a register."""
    require(all(type(w) is int and 1 <= w <= 256 for w in widths), "scalar widths")
    require(predecessors and all(type(i) is int and 0 <= i < len(widths)
                                 for i in predecessors), "edge variables")
    edges = sorted(predecessors)
    for i in edges:
        names = predecessors[i]
        require(type(names) is list and 1 <= len(names) <= 4 and
                all(type(n) is str and n for n in names) and len(set(names)) == len(names)
                and widths[i] == (1 if len(names) <= 2 else 2), "predecessor list")
    require(prod(len(predecessors[i]) for i in edges) <= 256, "projection budget")
    inputs = [i for i in range(len(widths)) if i not in predecessors]
    ws = [widths[i] for i in inputs]

    def tree(expr, choice, seen):
        op, w, *args = expr
        if op == "var":
            require(not args and type(w) is int and w in inputs, "unavailable register")
            return ["in", inputs.index(w), widths[w]]
        require(type(w) is int and 1 <= w <= 256, "width")
        if op == "lit":
            value, = args
            require(value in ("0","1","-1"), "integer literal")
            return literal(w, int(value))
        if op == "G_PHI":
            edge, *incoming = args
            kind, i = edge
            require(seen is not None and kind == "var" and type(i) is int and
                    i in choice and i not in seen, "invalid or reused edge")
            seen.add(i)
            require(len(incoming) == len(predecessors[i]) and
                    all(a[0] in ("var","lit") for a in incoming), "incoming operands")
            value = tree(incoming[choice[i]], choice, None)
            require((value[2] if value[0] == "in" else value[1]) == w, "incoming width")
            return value
        return op, w, [tree(a, choice, seen) for a in args]

    dst = tree(target, {}, None)
    # Every real edge is covered. Spare selector encodings in girs alias the last edge.
    for indices in product(*(range(len(predecessors[i])) for i in edges)):
        choice = dict(zip(edges,indices,strict=True))
        seen = set()
        src = tree(source, choice, seen)
        require(seen == predecessors.keys(), "unused predecessor evidence")
        yield [[i,predecessors[i][choice[i]]] for i in edges], Graph().dag(ws, ["true"], [(src,dst)])


def verify(widths, predecessors, source, target, saved=None):
    bindings, jobs = zip(*projections(widths, predecessors, source, target), strict=True)
    request = dict(widths=widths, source=source, target=target)
    result = dict(**proof_identity(), request=request, edges=bindings, proofs=prove(jobs))
    if saved is None:
        saved = dict(result, proofs=prove(jobs))
    require(canonical(saved) == canonical(result), "changed predecessor evidence")
    return result
