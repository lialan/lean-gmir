"""Optional comparison with the pinned verifier's own typing and value model."""
from collections import Counter
import sys

from applications import BASELINE
from catalog import CONSUMER
from fold_hooks import inventory, propose
from worker import require

sys.path.insert(0, str(CONSUMER / "tools/gisel-egraph"))
import verify_rules as oracle


def compare():
    expected, jobs = {}, []
    for name, dag, skip in inventory():
        if dag:
            opcode, widths, args = dag["nodes"][0]
            inputs = tuple(a[1] for a in args)
            jobs.append(dag)
        else:
            opcode, widths, inputs = "", skip["results"], tuple(skip["args"])
        for i,w in enumerate(widths[:4]):
            # The legacy verifier probes only the first four projections.
            imm = int(opcode.split(":")[1]) if opcode.partition(":")[0] in oracle.IMMEDIATE else None
            key = name, inputs, w, imm, i
            require(key not in expected, "duplicate typing")
            expected[key] = dag
    propose(jobs)
    matched = Counter()
    for name, lhs, *_ in oracle.rules_from_llc(BASELINE):
        if not name.startswith("fold-"):
            continue
        expr = oracle.parse(oracle.tokenize(lhs))
        op = expr[0]
        for t in oracle.typings(expr, oracle.DIV_WIDTHS if op in oracle.SLOW else oracle.WIDTHS):
            side = oracle.Side(t, [], False)
            try:
                value, poison = side.build(expr, None)
            except oracle.IllTyped:
                continue
            imm = side.attr(expr) if op in oracle.IMMEDIATE else None
            slot = side.attr(expr) if op in oracle.PROJECTIONS else 0
            key = name, tuple(t.vars.values()), value.size(), imm, slot
            require(key in expected, f"unexpected typing {key}")
            dag = expected.pop(key)
            if dag is None:
                matched["excluded"] += 1
                continue
            args = dag["nodes"][0][2]
            bindings = [(t.var(k),oracle.bv(int(x,16),w)) for k,(_,w,x) in zip(t.vars,args,strict=True)]
            bits = int(dag["outputs"][slot][1][2],16)
            z3 = oracle.z3
            ok = z3.And(*side.defined, z3.Not(poison), value == bits)
            require(z3.is_true(z3.simplify(z3.substitute(ok,*bindings))), f"fold disagreement {key}")
            matched["checked"] += 1
    require(not expected, f"unmatched typings {list(expected)[:3]}")
    print("Legacy fold projections", dict(matched))


if __name__ == "__main__":
    compare()
