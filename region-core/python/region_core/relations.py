"""Relation rows that follow from one region alone.

Discovery writes them and the checker derives them again.
"""
from .canon import local_id


def refines(old, new):
    return dict(op="refines", old=dict(read=old), new=dict(read=new))


def required_relation(out, view):
    """The need of one output. The readers of a view `not` are branches with exchanged successors."""
    relation = refines(out["old"], out["new"])
    return dict(relation, op="refines-complement") if view == "not" else relation


def row(region, where, port, ty, relation, source, evidence):
    """One relation. `relation` is `refines(old, new)`, or the same for the complement of the old value.
    The domain `cut` says that it holds for each pair of states that stop at the boundary."""
    result = dict(regionId=region, boundaryId=where, portId=port, type=ty, relation=relation, domain="cut",
                  source=source, status="unresolved", evidence=evidence)
    result["id"] = local_id(result)
    return result


def port_cuts(doc):
    """Map each port id to its cut and its view. Build it once for all regions."""
    return {p["id"]: (c["id"], p["view"]) for c in doc["cuts"] for p in c["ports"]}


def duties_of(relations):
    """Map each region to the ids of its requirements, then of its loop duties."""
    table = {}
    for x in (x for b in relations["boundaries"] for x in b["requires"]):
        table.setdefault(x["regionId"], []).append(x["id"])
    for x in relations["obligations"]:
        for r in dict.fromkeys(x["regions"]):
            table.setdefault(r, []).append(x["id"])
    return table


def required(cuts, r):
    """What the readers of the outputs need. `cuts` comes from `port_cuts`."""
    return [row(r["id"], cuts[o["id"]][0], o["id"], o["type"], required_relation(o, cuts[o["id"]][1]),
                "structure", o["uses"]) for o in r["exits"][0]["outputs"]]


def offered(r):
    """What the code before the region supplies. A one-sided input has no mate."""
    return [row(r["id"], r["boundaryIds"][0], p["id"], p["type"], refines(p["old"], p["new"]), "structure",
                [dict(kind=p["origin"])]) for p in r["entry"]["inputs"] if p["origin"] != "one-sided"]


def frame_of(graphs, uses, covered):
    """Values that the readers of the outputs need and the region keeps."""
    frame = {}
    for rows in uses:
        for x in rows:
            if x["kind"] != "operand":
                continue
            a, b = graphs[0].index[x["old"]], graphs[1].index[x["new"]]
            for k, (o, n) in enumerate(zip(graphs[0].operands[a], graphs[1].operands[b])):
                i, j = graphs[0].producer(o), graphs[1].producer(n)
                if k != x["index"] and i not in covered[0] and j not in covered[1] and o not in graphs[0].const:
                    frame[graphs[0].name(o), graphs[1].name(n)] = dict(
                        old=graphs[0].name(o), new=graphs[1].name(n), type=graphs[0].types[o], condition="unchanged")
    return [frame[k] for k in sorted(frame)]
