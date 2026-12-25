"""Share local statements while keeping every application and premise explicit."""
from graphlib import CycleError, TopologicalSorter

from . import evidence, profiles, schema
from .canon import digest, local_id, require


def node(kind, *, statement=None, instance=None, needs=(), requires=(), ensures=(), effects=None, covered=None,
         status="unresolved", extensions=()):
    row = dict(kind=kind, statementKey=statement, instanceKey=instance, dependencies=sorted(needs),
               semanticExtensions=list(extensions),
               requires=list(requires), ensures=list(ensures), effectSummary=effects, coveredIds=covered, status=status)
    row["id"] = local_id(row)
    return row


def of_edges(given):
    """The contextual statements of the facts about PHIs."""
    return {key for name, key in given.items() if name.startswith("edge-")}


def build(plan, contract, coverage, regions, relations, instances, theorem=None, composition=None):
    """`theorem` names the kernel-checked theorem about the whole function, and `composition` is its input.

    If the composition uses the certificates of the regions, the theorem covers each application, context,
    boundary and loop, so every node is checked. If it has steps `planned` or `float`, it uses only the certificates
    of these steps. Then the root rests on them, and the statements of the regions, which can be refuted,
    are no premise: their nodes keep the status that they have without a theorem. Ids ignore the status.
    The same applies to a memory composition. Its steps `certified` name the certificates, and it can have none.

    A region with a contextual certificate rests on that statement in the same way. Its own statement is
    no premise, unless another region uses it. The statement of a fact about a PHI (`edge-N`) belongs to no
    region. The theorem rests on it too.
    """
    used = evidence.planned(composition) if theorem is not None else {}
    given = evidence.contextual(composition) if theorem is not None else {}
    # A contextual or planned application can read definitions outside a region.
    # Use the enclosing domain for those applications and the root. A template
    # itself states only the generic proposition.
    whole_domain = contract.get("semanticExtensions", [])
    alone = theorem is not None and evidence.alone(composition)
    by_region = {x["regionId"]: x for x in instances}
    nodes, templates, specs, where = [], {}, {}, {}
    for x in instances:
        key = x["statementKey"]
        templates[key] = templates.get(key, False) or x["status"] == "PROVED"
    edges_used = of_edges(given)
    needed = {given.get(x["regionId"], x["statementKey"]) for x in instances} | edges_used
    idle = templates.keys() - needed if given else set()
    templates.update((key, True) for key in given.values())
    for key, proved in sorted(templates.items(), key=lambda x: (x[0] not in idle, x[0])):
        row = node("local", statement=key, status="checked" if proved else "unresolved",
                   extensions=whole_domain if key in edges_used else ())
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
            extensions=whole_domain if r["id"] in given else profiles.local_extensions(r),
            instance=x and x["instanceKey"], effects=r["effects"], covered=dict(region=r["id"],
                old=r["source"]["coveredIds"], new=r["target"]["coveredIds"]))
    for b in coverage["contextBlocks"]:
        add(("context", b["id"]), "context", b["inPorts"], b["outPorts"], covered=b["id"],
            extensions=b["semanticExtensions"])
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
            needs.add(templates[given.get(k[1], spec["statement"])])
        row = node(**spec, needs=needs)
        nodes.append(row)
        ids[k] = row["id"]
    for cut in plan["cuts"]:
        ports = [p["id"] for p in cut["ports"]]
        nodes.append(node("boundary", needs={ids[where[p]] for p in ports}, requires=ports, covered=cut["id"]))
    aside = len(nodes) if alone else len(idle)   # The nodes before this one are no premise of the theorem.
    if alone:
        for name, places in used.items():
            nodes.append(node("planned", statement=name.removesuffix(".gmir"), covered=places, extensions=whole_domain))
        nodes.append(node("composition", needs={x["id"] for x in nodes[aside:]}, covered=digest(composition),
                          extensions=whole_domain))
    loops = {}
    for x in relations["obligations"]:
        loops.setdefault(x["loop"], []).append(x)
    whole = nodes[-1]["id"] if alone else None
    for loop, rows in sorted(loops.items()):
        nodes.append(node("loop", needs={whole} if alone else {ids["apply", r] for x in rows for r in x["regions"]},
                          requires=[x["id"] for x in rows], covered=loop, extensions=whole_domain))
    nodes.append(node("root", needs={x["id"] for x in nodes[aside:]}, ensures=[
        local_id(o) for o in contract["observations"]], covered=coverage["status"], extensions=whole_domain))
    users = {x["id"]: [] for x in nodes}
    for x in nodes:
        for dep in x["dependencies"]:
            users[dep].append(x["id"])
    if theorem is not None:
        for x in nodes[aside:]:
            x["status"] = "checked"
    return schema.stamp("ProofPlan/v1", alignmentHash=digest(plan), contractHash=digest(contract),
                        nodes=nodes, users=users, theorem=theorem)


def validate(doc, regions, coverage, instances, relations=None, composition=None):
    """Check the saved DAG independently of reconstruction from the plan.

    With `relations`, each loop node must rest on each region that one of the
    duties of that loop names. If the `composition` of the theorem has steps
    `planned`, the root and each loop rest on the certificates of these steps,
    and on no statement of a region. A region with a contextual certificate
    rests on that statement, and not on its own. The same applies
    to a memory composition and its steps `certified`, also if it has none.
    """
    used = evidence.planned(composition) if doc["theorem"] is not None else {}
    given = evidence.contextual(composition) if doc["theorem"] is not None else {}
    alone = doc["theorem"] is not None and evidence.alone(composition)
    needed = {given.get(x["regionId"], x["statementKey"]) for x in instances} | of_edges(given)
    proved = {x["statementKey"] for x in instances if x["status"] == "PROVED"} | set(given.values())
    steps, whole, premises = {}, None, set()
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
        premise = kind in ("planned", "composition", "loop", "root") if alone else (
            not given or kind != "local" or row["statementKey"] in needed)
        require(row["status"] == "checked" if doc["theorem"] is not None and premise else
                kind == "local" or row["status"] == "unresolved", "proof-plan.nodes unsupported promotion")
        require(kind != "local" or row["status"] != "checked" or row["statementKey"] in proved,
                "proof-plan.nodes a checked statement without a proof")
        if (alone or given) and premise:
            require(deps <= premises, "proof-plan.nodes the theorem does not use this premise")
            premises.add(key)
        if kind == "planned":
            name = str(row["statementKey"]) + ".gmir"
            require(used.get(name) == at and name not in steps, "proof-plan.nodes planned step")
            steps[name] = key
        if kind == "composition":
            require(alone and whole is None and at == digest(composition) and steps.keys() == used.keys()
                    and deps == set(steps.values()), "proof-plan.nodes composition")
            whole = key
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
                require(row["instanceKey"] == x["instanceKey"] and templates.get(given.get(rid, x["statementKey"])) in deps,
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
                    and (deps == {whole} if alone else {apps.get(r) for x in duties[at] for r in x["regions"]} <= deps),
                    "proof-plan.nodes loop")
            loops.add(at)
        if kind == "root":
            require(deps == (premises - {key} if alone or given else seen.keys()) and (whole is not None or not alone),
                    "proof-plan.nodes root")
        seen[key], uses[key] = row, []
        for d in deps:
            uses[d].append(key)
    require(relations is None or loops == duties.keys(), "proof-plan.nodes loop coverage")
    require(applied == expected.keys() and context == blocks.keys() and uses == doc["users"],
            "proof-plan.nodes coverage")
