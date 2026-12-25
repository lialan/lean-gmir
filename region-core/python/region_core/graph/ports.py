"""Recover data dependencies from matched values after region closure."""
from graphlib import CycleError, TopologicalSorter

from .. import profiles
from ..canon import local_id, require
from .relate import Correspondence, pairs_of


def joints_of(plan):
    """Names of the value pairs that one region establishes for another region."""
    return {(p["oldRead"]["def"], p["newRead"]["def"]) for c in plan["cuts"] for p in c["ports"]
            if any(x["kind"] == "region" for x in p["evidence"])}


def check_order(joints, regions):
    """No region relies on its own output, also not through other regions."""
    makers = {(o["old"], o["new"]): r["id"] for r in regions for o in r["exits"][0]["outputs"]}
    needs = {r["id"]: {makers[k] for p in r["entry"]["inputs"] if (k := (p["old"], p["new"])) in joints and k in makers}
             for r in regions}
    try:
        TopologicalSorter(needs).prepare()
    except CycleError as exc:
        require(False, "regions[] rely on each other in a cycle: " + " ".join(exc.args[1]))


def interfaces(graphs, blocks, regions, steps):
    """Populate the interfaces of compressed runs, without trusting in/outPorts."""
    old, new = graphs
    context = [dict(b, inPorts=set(), outPorts=set()) for b in blocks]
    owner, pairs = {}, []
    for k, block in enumerate(context):
        require(block["id"] == local_id(dict(oldNodes=block["oldNodes"], newNodes=block["newNodes"],
                                              map=block["map"], side="context")), "contextBlocks[].id")
        members = pairs_of([block], old, new)
        block["semanticExtensions"] = profiles.dependencies(
            g.instrs[i] for pair in members for g, i in zip(graphs, pair))
        for pair in members:
            require(pair not in owner, "contextBlocks[] duplicate pair")
            owner[pair] = k
            pairs.append(pair)
    outputs, demands, sources = {}, {}, {}
    for r in regions:
        for out in r["exits"][0]["outputs"]:
            outputs.setdefault((out["old"], out["new"]), set()).add(out["id"])
            for site in out["uses"]:
                if site["kind"] in ("operand", "write"):
                    key = (site["kind"], site["old"], site["new"], site["index"])
                    require(key not in demands, "ambiguous use")
                    demands[key] = out["id"]

    def route(o, n, consumer=None, port=None):
        values = o, n
        indices = tuple(g.producer(v) if v is not None else None for g, v in zip(graphs, values))
        src = owner.get(indices)
        if src is not None and src == consumer:
            return
        names = tuple(g.name(v) if v is not None else None for g, v in zip(graphs, values))
        if port is None:
            port = local_id(dict(kind="context-read", old=names[0], new=names[1]))
        if consumer is not None:
            context[consumer]["inPorts"].add(port)
        kinds = {g.value[v][0] for g, v in zip(graphs, values) if v is not None}
        if "merge" in kinds or any(i is not None and g.is_phi[i] for i, g in zip(indices, graphs)):
            kind = "loop-or-merge"
        elif src is not None:
            context[src]["outPorts"].add(port)
            return
        elif None in values:
            kind = "one-sided"
        elif kinds == {"entry"}:
            kind = "entry"
        elif o in old.const and n in new.const:
            kind = "literal"
        elif len(outputs.get(names, ())) == 1:
            kind = "output"
        else:
            kind = "unresolved-source"
        row = dict(id=port, kind=kind, old=names[0], new=names[1],
                   via=next(iter(outputs[names])) if kind == "output" else None)
        require(sources.setdefault(port, row) == row, "conflicting source")

    for r in regions:
        for p in r["entry"]["inputs"]:
            require(p["id"] == local_id({k: v for k, v in p.items() if k != "id"}), "entry.inputs[].id")
            route(old.lookup[p["old"]] if p["old"] is not None else None,
                  new.lookup[p["new"]] if p["new"] is not None else None, port=p["id"])
    # Edge transfers, guards and observations are cut/loop duties. They
    # cannot serve as already established same-iteration operands.
    for o, n, site, _ in Correspondence(old, new, pairs).demands(steps):
        if site["kind"] not in ("operand", "write"):
            continue
        dest = owner[old.index[site["old"]], new.index[site["new"]]]
        key = (site["kind"], site["old"], site["new"], site["index"])
        if key in demands:
            context[dest]["inPorts"].add(demands[key])
        else:
            route(o, n, dest)
    for b in context:
        for key in ("inPorts", "outPorts"):
            b[key] = sorted(b[key])
    return context, sorted(sources.values(), key=lambda x: x["id"])
