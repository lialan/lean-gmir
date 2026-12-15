"""Check unconditional integer sibling proposals under a complete width schedule."""
import sys

from candidates import proof_identity, prove
from catalog import TOOL, literal
from worker import canonical, require

sys.path.insert(0, str(TOOL))
from girs import ir, ops, sibling


def _lower(widths, pairs):
    nodes = []

    def visit(expr):
        key, w, *args = expr
        if key == "var":
            return ["in",w,widths[w]]
        if key == "lit":
            return literal(w,int(args[0]))
        info, _, slot = ops.parse(key)
        results = [e[1] for e in sibling.results_of(expr,widths)]
        require(results[slot] == w and (len(results) == 1 or results[1] == 1), "result slot")
        node = [info.name if len(results) > 1 else key, results, [visit(a) for a in args]]
        if node not in nodes:
            nodes.append(node)
        return ["n",nodes.index(node),slot]

    outputs = [[visit(a),visit(b)] for a,b in pairs]
    return dict(inputs=list(widths), guard=["true"], nodes=nodes, outputs=outputs)


def schedules(widths, root, siblings, replacement, others, maps):
    """None in others retains the corresponding sibling. Inputs are stable."""
    require(1 <= len(siblings) == len(others) <= sibling.MAX_SIBLINGS, "sibling count")
    require(1 <= len(widths) <= 16 and all(type(w) is int and 1 <= w <= 256 for w in widths),
            "scalar widths")
    domain = set(widths)

    def check(expr, source):
        key, w, *args = expr
        if key == "var":
            require(not args and type(w) is int and 0 <= w < len(widths), "input index")
            return
        require(type(w) is int and 1 <= w <= 256, "scalar width")
        domain.add(w)
        if key == "lit":
            require(args in (["0"],["1"],["-1"]), "integer literal")
            return
        require(key in ("G_AND","G_OR","G_XOR","G_ADD","G_SUB","G_ICMP:ult") or
                (not source and key in ("G_UADDO","G_UADDO#1","G_USUBO","G_USUBO#1")),
                "sibling opcode")
        for arg in args:
            check(arg, source)

    pairs = sibling.pairs_of(root,replacement,siblings,others)
    for a,b in pairs:
        check(a, True)
        check(b, False)
        require(ir.is_op(a) and ir.well_typed(a,widths) and ir.well_typed(b,widths)
                and ir.width(a,widths) == ir.width(b,widths), "ill-typed pattern")
    require({i for a,_ in pairs for i in ir.variables(a)} == set(range(len(widths))),
            "unbound sibling input")
    primary = dict(source_json=ir.to_json(root),replacement_json=ir.to_json(replacement))
    records = [dict(source_json=ir.to_json(s),stays=r is None,
                    replacement_json=None if r is None else ir.to_json(r))
               for s,r in zip(siblings,others,strict=True)]
    extra = sorted(set(range(len(widths))) - set(ir.variables(root)))
    rule = dict(**primary,vw=widths,region=dict(outputs=[primary],siblings=records,sibling_vars=extra))
    require(sibling.structural(rule), "sibling structure or repeated read")
    require(maps, "empty width domain")
    require(all(len(m) == len(domain) and {w for w,_ in m} == domain and
                all(type(w) is type(v) is int and 1 <= v <= 256 for w,v in m) for m in maps),
            "incomplete width map")
    require(len({tuple(sorted(map(tuple,m))) for m in maps}) == len(maps), "duplicate width map")
    jobs = []
    for mapping, sched in zip(maps,sibling.rule_schedules(rule,maps),strict=True):
        require(sched is not None, "ill-typed schedule")
        ps, vw, applied = sched
        require(applied == dict(mapping), "changed schedule")
        require(len(ps) == len(pairs) and all(ir.well_typed(a,vw) and ir.width(a,vw) == ir.width(b,vw)
                                              for a,b in ps), "source or output width")
        jobs.append(_lower(vw,ps))
    return rule, jobs


def verify(widths, root, siblings, replacement, others, maps, saved=None):
    rule, jobs = schedules(widths,root,siblings,replacement,others,maps)
    initial = proof_identity()
    result = dict(**initial,rule=rule,maps=maps,proofs=prove(jobs))
    if saved is None:
        saved = dict(result, proofs=prove(jobs))
    require(canonical(saved) == canonical(result), "changed sibling evidence")
    require(initial == proof_identity(), "checker changed during sibling replay")
    return result
