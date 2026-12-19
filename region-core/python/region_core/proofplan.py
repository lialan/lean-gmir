"""Share local statements while keeping every application and premise explicit."""
from graphlib import CycleError, TopologicalSorter

from . import schema
from .canon import digest, local_id, require


def node(kind, *, statement=None, instance=None, needs=(), requires=(), ensures=(), effects=None, covered=None,
         status="unresolved"):
    row = dict(kind=kind, statementKey=statement, instanceKey=instance, dependencies=sorted(needs),
               requires=list(requires), ensures=list(ensures), effectSummary=effects, coveredIds=covered, status=status)
    row["id"] = local_id(row)
    return row


def build(plan, contract, coverage, regions, relations, instances, theorem=None):
    """`theorem` names the kernel-checked theorem about the whole function. With it every node is
    checked: the theorem covers each application, context, boundary and loop. Ids ignore the status."""
    by_region = {x["regionId"]: x for x in instances}
    nodes, templates, specs, where = [], {}, {}, {}
    for x in instances:
        key = x["statementKey"]
        templates[key] = templates.get(key, False) or x["status"] == "PROVED"
    for key, proved in sorted(templates.items()):
        row = node("local", statement=key, status="checked" if proved else "unresolved")
        nodes.append(row)
        templates[key] = row["id"]

    def add(label, kind, requires, ensures, **kw):
        require(label not in specs, "proof-plan duplicate claim")
        specs[label] = dict(kind=kind, requires=requires, ensures=ensures, **kw)
        for p in ensures:
            require(p not in where, "proof-plan conflicting producers")
            where[p] = label

    for r in regions:
        x = by_region.get(r["id"])
        add(("apply", r["id"]), "apply", [p["id"] for p in r["entry"]["inputs"]],
            [o["id"] for o in r["exits"][0]["outputs"]], statement=x and x["statementKey"],
            instance=x and x["instanceKey"], effects=r["effects"], covered=dict(region=r["id"],
                old=r["source"]["coveredIds"], new=r["target"]["coveredIds"]))
    for b in coverage["contextBlocks"]:
        add(("context", b["id"]), "context", b["inPorts"], b["outPorts"], covered=b["id"])
    for s in coverage["sources"]:
        add(("source", s["id"]), "source", [s["via"]] if s["via"] else [], [s["id"]], covered=s)

    # A compressed run can span both sides of a change after scheduling.
    # Break such cycles with an explicit unresolved premise, never a self-proof.
    edges = {k: {where[p] for p in spec["requires"]} for k, spec in specs.items()}
    blocked = {}
    while True:
        try:
            order = tuple(TopologicalSorter({k: sorted(v) for k, v in edges.items()}).static_order())
            break
        except CycleError as exc:
            path = exc.args[1]
            a, b = path[0], path[1]
            edges[b].remove(a)
            ports = sorted(p for p in specs[b]["requires"] if where[p] == a)
            gap = node("gap", covered=dict(reason="cyclic-context", ports=ports,
                                           consumer=list(b), producer=list(a)))
            nodes.append(gap)
            blocked.setdefault(b, []).append(gap["id"])
    ids = {}
    for k in order:
        spec = specs[k]
        needs = {ids[d] for d in edges[k]} | set(blocked.get(k, ()))
        if spec.get("statement"):
            needs.add(templates[spec["statement"]])
        row = node(**spec, needs=needs)
        nodes.append(row)
        ids[k] = row["id"]
    for cut in plan["cuts"]:
        ports = [p["id"] for p in cut["ports"]]
        nodes.append(node("boundary", needs={ids[where[p]] for p in ports}, requires=ports, covered=cut["id"]))
    loops = {}
    for x in relations["obligations"]:
        loops.setdefault(x["loop"], []).append(x)
    for loop, rows in sorted(loops.items()):
        nodes.append(node("loop", needs={ids["apply", r] for x in rows for r in x["regions"]},
                          requires=[x["id"] for x in rows], covered=loop))
    nodes.append(node("root", needs={x["id"] for x in nodes}, ensures=[
        local_id(o) for o in contract["observations"]], covered=coverage["status"]))
    users = {x["id"]: [] for x in nodes}
    for x in nodes:
        for dep in x["dependencies"]:
            users[dep].append(x["id"])
    if theorem is not None:
        for x in nodes:
            x["status"] = "checked"
    return schema.stamp("ProofPlan/v1", alignmentHash=digest(plan), contractHash=digest(contract),
                        nodes=nodes, users=users, theorem=theorem)


def validate(doc, regions, coverage, instances, relations=None):
    """Check the saved DAG independently of reconstruction from the plan.

    With `relations`, each loop node must rest on each region that one of the
    duties of that loop names.
    """
    duties, apps, loops = {}, {}, set()
    for x in (relations or {}).get("obligations", ()):
        duties.setdefault(x["loop"], []).append(x)
    seen, owner, templates, applied, uses, context = {}, {}, {}, set(), {}, set()
    by_region = {x["regionId"]: x for x in instances}
    expected = {r["id"]: r for r in regions}
    blocks = {b["id"]: b for b in coverage["contextBlocks"]}
    for row in doc["nodes"]:
        key, kind, at = row["id"], row["kind"], row["coveredIds"]
        deps = set(row["dependencies"])
        require(key not in seen and deps <= seen.keys(), "proof-plan.nodes duplicate, cycle or dangling dependency")
        require(row["status"] == "checked" if doc["theorem"] is not None else
                kind == "local" or row["status"] == "unresolved", "proof-plan.nodes unsupported promotion")
        if kind == "local":
            require(row["statementKey"] not in templates, "proof-plan.nodes duplicate template")
            templates[row["statementKey"]] = key
        if kind == "apply":
            rid = at["region"]
            require(rid in expected and rid not in applied, "proof-plan.nodes application")
            applied.add(rid)
            apps[rid] = key
            r = expected[rid]
            require(row["requires"] == [p["id"] for p in r["entry"]["inputs"]] and
                    row["ensures"] == [p["id"] for p in r["exits"][0]["outputs"]], "proof-plan.nodes ports")
            if rid in by_region:
                x = by_region[rid]
                require(row["instanceKey"] == x["instanceKey"] and templates[x["statementKey"]] in deps,
                        "proof-plan.nodes instance")
        if kind == "context":
            require(at in blocks and at not in context and row["requires"] == blocks[at]["inPorts"]
                    and row["ensures"] == blocks[at]["outPorts"], "proof-plan.nodes context")
            context.add(at)
        if kind in ("context", "apply", "source", "boundary"):
            for p in row["requires"]:
                require(owner.get(p) in deps or any(seen[d]["kind"] == "gap" and p in
                        seen[d]["coveredIds"]["ports"] for d in deps), "proof-plan.nodes missing source")
            for p in row["ensures"]:
                require(p not in owner, "proof-plan.nodes duplicate source")
                owner[p] = key
        if kind == "loop" and relations is not None:
            require(at in duties and at not in loops and row["requires"] == [x["id"] for x in duties[at]]
                    and {apps.get(r) for x in duties[at] for r in x["regions"]} <= deps, "proof-plan.nodes loop")
            loops.add(at)
        if kind == "root":
            require(deps == seen.keys(), "proof-plan.nodes root")
        seen[key], uses[key] = row, []
        for d in deps:
            uses[d].append(key)
    require(relations is None or loops == duties.keys(), "proof-plan.nodes loop coverage")
    require(applied == expected.keys() and context == blocks.keys() and uses == doc["users"],
            "proof-plan.nodes coverage")
