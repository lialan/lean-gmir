"""Offline checks on the actual llc dump. Never authorize a dynamic merge."""
import subprocess

from candidates import PROVER, prove
from catalog import Graph, literal
from coverage_report import OUT
from replay import sample
from worker import call, canonical, digest, identity, require

WIDTHS = (1, 2, 3, 8, 16, 32, 64)


def patterns():
    for op in ("add", "mul", "and", "or", "xor"):
        f = "G_" + op.upper()
        yield op + "-comm", f"({f} ?a ?b)", f"({f} ?b ?a)", False
        yield op + "-assoc", f"({f} ({f} ?a ?b) ?c)", f"({f} ?a ({f} ?b ?c))", False
    for op, arg in (("add","0"), ("sub","0"), ("mul","1"), ("and","-1"),
                    ("or","0"), ("xor","0")):
        suffix = {"0":"zero", "1":"one", "-1":"ones"}[arg]
        yield op + "-" + suffix, f"(G_{op.upper()} ?a {arg})", "?a", False
    for op in ("and", "or", "sub", "xor"):
        drops = op in ("sub", "xor")
        yield op + "-self", f"(G_{op.upper()} ?a ?a)", "0" if drops else "?a", drops
    for op in ("and", "mul", "or"):
        c = "-1" if op == "or" else "0"
        yield op + ("-ones" if c == "-1" else "-zero"), f"(G_{op.upper()} ?a {c})", c, True


def match(lines):
    by_name = {line.partition(": ")[0]:line for line in lines}
    require(len(by_name) == len(lines), "duplicate rule")
    for name, lhs, rhs, drops in patterns():
        expected = f"{name}: {lhs} => {rhs}" + (" ; exact-defined: a" if drops else "")
        require(by_name.pop(name, None) == expected, "changed rule " + name)
    return sorted(by_name)


def statements(lhs, rhs, drops, w):
    def parse(text):
        tokens = iter(text.replace("(", "( ").replace(")", " )").split())

        def visit():
            token = next(tokens)
            if token == "(":
                node = next(tokens), w, [visit(), visit()]
                require(next(tokens) == ")", "arity")
                return node
            if token.startswith("?"):
                return ["in", "abc".index(token[1:]), w]
            return literal(w, int(token))

        result = visit()
        require(next(tokens, None) is None, "trailing tokens")
        return result

    ws = [w] * len({x for x in "abc" if "?" + x in lhs})
    a, b = parse(lhs), parse(rhs)
    yield Graph().dag(ws, ["true"], [(a,b)])
    yield Graph().dag(ws, ["defined",w,0] if drops else ["true"], [(b,a)])


def report():
    path = OUT / "egraph.json"
    path.unlink(missing_ok=True)
    binary = OUT / "plugin/bin/llc"
    dump = subprocess.run([binary, "-mtriple=amdgcn-amd-amdhsa", "-x", "mir",
                           "-run-pass=gisel-egraph-combiner", "-gisel-egraph-print-rules",
                           "-o", "/dev/null", "-"], input="---\nname: f\nbody: |\n  bb.0:\n...\n",
                          capture_output=True, text=True, check=True, timeout=30).stderr
    lines = dump.splitlines()
    require(len(lines) == 579, "unexpected rule inventory")
    unsupported = match(lines)
    jobs = []
    rows = []
    for name, lhs, rhs, drops in patterns():
        for w in WIDTHS:
            for direction, d in zip(("forward","reverse"), statements(lhs,rhs,drops,w), strict=True):
                rows.append(dict(rule=name,width=w,direction=direction))
                jobs.append(d)
    # Exhibit a defined input separately for each guard and orientation.
    for i in range(0,len(jobs),64):
        items = [dict(dag=d,samples=[[sample(w,0) for w in d["inputs"]]]) for d in jobs[i:i+64]]
        for result in call("evalBatch",items):
            witness, = result["rows"]
            require(witness["guard"] and witness["refines"] and
                    "poison" not in witness["outputs"][0], "missing defined witness")
    proofs = prove(jobs)
    require(proofs == prove(jobs), "e-graph replay mismatch")
    for row, p in zip(rows,proofs,strict=True):
        row.update(p)
    path.write_bytes(canonical(dict(scope="offline stable scalar only", dump=digest(dump),
                                    checker=identity(), prover=digest(PROVER.read_text()),
                                    unsupported=unsupported, checks=rows)))
    print("e-graph", len(lines)-len(unsupported), "/", len(lines), "rules,", len(rows), "directions")


if __name__ == "__main__":
    report()
