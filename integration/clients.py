"""Trace static Python import paths to Z3, including function-local imports."""
import argparse
import ast
from collections import deque
from pathlib import Path
import subprocess

from catalog import CONSUMER, PIN, TOOL
from coverage_report import OUT
from worker import canonical, digest, load, require


# In order within sections 7.1 and 7.2 of the reviewed plan. A module can
# implement several roles. A source reference does not prove runtime use.
ROLES = {
    "backend": ("smt oracle", "worker", "Registry and reconstructed scalar proofs", "General query scheduling"),
    "products": ("smt", "worker", "Concrete BitVec product theorems", "General product abstraction"),
    "encoder": ("ops smt", "generic", "Pure scalar DAG", "All consumer signatures and flags"),
    "discovery": ("discover egraph", "discovery", "Pilot windows and replayed counterexamples", "Full candidate bank"),
    "choices": ("smt", "choices", "Private and shared byte fixtures", "General choice coupling and UB"),
    "guards": ("precond valuefacts", "fact_implication", "Catalog fact queries, FP literals, exact inverses and exception masks", "General guard synthesis and emitted predicate correspondence"),
    "synthesis": ("synth", "synthesis", "All ordinary clause searches, mask minimization and catalog dominance", "General CEGIS and target eligibility"),
    "recipes": ("ir discover smt emit", "recipes", "Closed integers and 38 symbolic catalog mappings", "FP constants and general application bindings"),
    "regions": ("region sibling vector", "vectors", "Stable integer tuples, reductions and bounded indices", "Out-of-range indices, choices and sibling discovery"),
    "joint": ("joint", "joint_check", "Stable scalar tuples", "General flag actions and external uses"),
    "floating": ("fp smt", "roundtrips", "Conversion proofs and fold samples", "Full FP environment and strict effects"),
    "intrinsics": ("amdgcn ops", "amdgcn", "Eight gfx1100 sample sets and Lean model correspondences", "Other modes and compiler equivalence"),
    "projections": ("ops ir", "projections", "Enumerated scalar PHI predecessors", "CFG, pointer and memory contracts"),
    "egraph": ("verify_rules", "egraph", "Offline rules, Add3 captures and folded MIR regions", "Remaining hooks and dynamic extractions"),
    "history": ("history parallel agenda joint_tasks mine", "history", "Pilot SQL replay", "Full campaign resume"),
    "catalog": ("known mine_joint gi-rule-synth admission", "recheck", "Pinned scalar import and recheck", "General refresh and import"),
    "release": ("gi-rule-synth emit joint_emit", "pilot", "Historical bytes and isolated build", "Qualified deployment manifest"),
    "probes": ("opcheck eval_fp_conversions eval_parallel", "opcheck", "LLVM samples and pilot timing", "Remaining operators and full parallel runs"),
}


def dispositions(clients):
    result = {}
    covered = set()
    modules = {Path(p).stem: p for p in clients["sources"]}
    for role, (names, test, checked, remaining) in ROLES.items():
        require(set(names.split()) <= modules.keys(), "missing client for " + role)
        sources = [modules[n] for n in names.split()]
        covered.update(sources)
        result[role] = dict(sources=sources, scope=checked, unresolved=remaining,
                            regression=f"tests/test_{test}.py")
    require(set(clients["direct"] + clients["lazy"]) <= covered, "unclassified solver client")
    return result


def dependencies(source):
    names = set()
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, ast.Import):
            names.update(a.name for a in node.names)
        elif isinstance(node, ast.ImportFrom):
            # The only relative package in this consumer is girs.
            base = ("girs." if node.level else "") + (node.module or "")
            base = base.rstrip(".")
            names.add(base)
            if base == "girs":
                names.update("girs." + a.name for a in node.names)
    return {"z3" if n.startswith("z3.") else n for n in names}


def references(source):
    """Locate z3 loads in the pinned code, including the lazy girs.oracle alias."""
    scopes = []
    sites = []

    class Visitor(ast.NodeVisitor):
        def visit_FunctionDef(self, node):
            scopes.append(node.name)
            self.generic_visit(node)
            scopes.pop()

        visit_AsyncFunctionDef = visit_ClassDef = visit_FunctionDef

        def visit_Name(self, node):
            if node.id == "z3" and isinstance(node.ctx, ast.Load):
                sites.append([node.lineno, ".".join(scopes) or "<module>"])

    Visitor().visit(ast.parse(source))
    return sorted(sites)


def paths(graph):
    routes = {}
    for root in graph:
        queue = deque([[root]])
        seen = {root}
        while queue:
            route = queue.popleft()
            name = route[-1]
            if "z3" in graph[name]:
                routes[root] = route + ["z3"]
                break
            for dep in sorted((graph[name] & graph.keys()) - seen):
                seen.add(dep)
                queue.append(route + [dep])
    return routes


def scan():
    inventory = load(OUT / "inventory.json")
    require(inventory["pin"] == PIN, "wrong consumer")
    raw = subprocess.check_output(["git","-C",CONSUMER,"ls-tree","-r","--name-only",PIN],
                                  text=True)
    original = {p for p in raw.splitlines() if p.endswith(".py")}
    working = {str(p.relative_to(CONSUMER)) for root in ("tools","test")
               for p in (CONSUMER/root).rglob("*.py")}
    require(working == original | {str((TOOL/"girs"/name).relative_to(CONSUMER))
                                  for name in ("admission.py","oracle.py")},
            "changed Python inventory")
    result = {}
    for version, files in [("original", original), ("patched", working)]:
        graph, names, hashes = {}, {}, {}
        uses = {}
        for path in sorted(files):
            if "/tests/" in path:
                continue
            source = (subprocess.check_output(["git","-C",CONSUMER,"show",PIN+":"+path])
                      if version == "original" else (CONSUMER/path).read_bytes())
            hashes[path] = digest(source.decode())
            p = Path(path)
            name = "girs." + p.stem if p.parent.name == "girs" else path
            names[name] = path
            if sites := references(source):
                uses[path] = sites
            graph[name] = dependencies(source)
        chains = paths(graph)
        direct = sorted(names[k] for k,v in chains.items() if len(v) == 2)
        require(direct == [p for p in inventory["z3Imports"][version] if "/tests/" not in p],
                "solver import mismatch")
        indirect = {names[k]:[names[n] for n in v[:-1]] for k,v in chains.items() if len(v) > 2}
        lazy = sorted(names[k] for k,v in graph.items() if "girs.oracle" in v)
        require(uses.keys() <= set(direct + lazy), "unaccounted solver reference")
        result[version] = dict(direct=direct, indirect=indirect, sources=hashes,
                               lazy=lazy, references=uses)
        print(version, len(direct), "direct and", len(indirect), "indirect importers,",
              len(lazy), "via girs.oracle,", sum(map(len,uses.values())), "z3 loads")
    return dict(pin=PIN, roles=dispositions(result["patched"]), scope="static girs imports outside tests", clients=result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    path = OUT / "clients.json"
    if parser.parse_args().check:
        require(path.read_bytes() == canonical(scan()), "changed import paths")
    else:
        path.write_bytes(canonical(scan()))
