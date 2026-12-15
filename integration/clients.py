"""Trace static Python import paths to Z3, including function-local imports."""
import argparse
import ast
from collections import deque
from pathlib import Path
import subprocess

from catalog import CONSUMER, PIN, TOOL
from coverage_report import OUT
from worker import canonical, digest, load, require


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
    return dict(pin=PIN, scope="static girs imports outside tests", clients=result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    path = OUT / "clients.json"
    if parser.parse_args().check:
        require(path.read_bytes() == canonical(scan()), "changed import paths")
    else:
        path.write_bytes(canonical(scan()))
