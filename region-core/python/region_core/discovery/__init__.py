"""Typed relation obligations at the ports of a plan.

Offers need evidence from the prefix. Requirements remain open even when
they also appear as offers. The checker derives the same requirements and
binds the loop duties to the composition theorem.
"""
from .. import schema
from ..canon import digest
from ..graph.loopdoc import loop_records, obligations
from ..graph.relate import pairs_of
from ..relations import offered, port_cuts, required


def discover(plan, regions, old, new, contract, budget):
    """Derive direct relations from sources, consumers and loop headers.

    `plan` carries the document and the context node map.
    """
    doc = plan.doc
    boundaries, cuts = {}, port_cuts(doc)

    def boundary(name):
        return boundaries.setdefault(name, dict(id=name, requires=[], offers=[], candidates=[], frame=[],
                                                progress=[], gaps=[]))

    for r in regions:
        for need in required(cuts, r):
            boundary(need["boundaryId"])["requires"].append(need)
        site = boundary(r["boundaryIds"][0])
        for p in r["entry"]["inputs"]:
            if p["origin"] == "one-sided":
                site["gaps"].append(dict(name="missing-source", port=p["id"]))
        site["offers"] += offered(r)
        for f in r["frame"]:
            site["frame"].append(dict(f, regionId=r["id"]))
        if not r["source"]["coveredIds"] and not r["target"]["coveredIds"]:
            site["gaps"].append(dict(name="try-other-cut", port=r["exits"][0]["outputs"][0]["id"]))
        if any(g["name"] == "verifier-limit" for g in r["gaps"]):
            site["gaps"].append(dict(name="needs-expansion", port=r["exits"][0]["outputs"][0]["id"]))
    records = loop_records(old, new, doc, pairs_of(plan.context, old, new))
    duties = obligations(records, doc, old, new, regions, contract["conclusion"])
    found = schema.stamp("RelationSet/v1", alignmentHash=digest(doc), regionIds=[r["id"] for r in regions],
                       boundaries=[boundaries[k] for k in sorted(boundaries)], obligations=duties)
    return found, []
