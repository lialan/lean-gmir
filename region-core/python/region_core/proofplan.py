"""Turn regions, context and obligations into one acyclic set of claims.

The plan is a function of the other evidence files, so a checker rebuilds it
and compares. Phase 1 resolves only local claims.
"""
from . import schema
from .canon import digest, local_id


def node(kind, *, statement=None, instance=None, needs=(), requires=(), ensures=(), effects=None, covered=None,
         status="unresolved"):
    row = dict(kind=kind, statementKey=statement, instanceKey=instance, dependencies=sorted(needs),
               requires=list(requires), ensures=list(ensures), effectSummary=effects, coveredIds=covered, status=status)
    row["id"] = local_id(row)
    return row


def build(plan, contract, coverage, regions, relations, instances):
    by_region = {x["regionId"]: x for x in instances}
    nodes, local, where = [], {}, {}
    for r in regions:
        x = by_region.get(r["id"])
        row = node("local", statement=x and x["statementKey"], instance=x and x["instanceKey"],
                   requires=[p["id"] for p in r["entry"]["inputs"]],
                   ensures=[p["id"] for p in r["exits"][0]["outputs"]], effects=r["effects"],
                   covered=dict(old=r["source"]["coveredIds"], new=r["target"]["coveredIds"]),
                   status="checked" if x and x["status"] == "PROVED" else "unresolved")
        local[r["id"]] = row["id"]
        where.update((p, row["id"]) for p in row["ensures"])
        nodes.append(row)
    context = [node("context", requires=b["inPorts"], ensures=b["outPorts"], covered=b["id"])
               for b in coverage["contextBlocks"]]
    nodes += context
    joints = []
    for cut in plan["cuts"]:
        needs = {where[p["id"]] for p in cut["ports"] if p["id"] in where}
        joints.append(node("boundary", needs=needs, requires=[p["id"] for p in cut["ports"]], covered=cut["id"]))
    nodes += joints
    loops = {}
    for x in relations["obligations"]:
        loops.setdefault(x["loop"], []).append(x)
    inductions = [node("loop", needs={local[r] for x in rows for r in x["regions"]}, requires=[x["id"] for x in rows])
                  for _, rows in sorted(loops.items())]
    nodes += inductions
    nodes.append(node("root", needs={x["id"] for x in nodes}, ensures=[
        local_id(o) for o in contract["observations"]], covered=coverage["status"]))
    table = {x["id"]: x for x in nodes}
    return schema.stamp("ProofPlan/v1", alignmentHash=digest(plan), contractHash=digest(contract),
                        nodes=list(table.values()))
