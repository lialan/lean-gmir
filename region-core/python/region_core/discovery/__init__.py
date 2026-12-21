"""Relation Discovery, minimal form: typed needs at the ports of one plan.

`offers` need evidence from the prefix. `requires` are open obligations. One
statement may appear in both and does not prove itself. Data may propose or
veto a relation. It never closes one.
"""
from .. import schema
from ..canon import digest
from ..exec import common
from ..graph.loopdoc import loop_records, obligations
from ..graph.relate import pairs_of
from ..relations import offered, port_cuts, required, row


def agrees(x, y, flip=False):
    """One sample `x ⊑ y`, or the same for the complement of `x`. Code with a loop gives a tuple for each sample.

    Each entry of a tuple has its own poison.
    """
    if type(x) is tuple:
        return type(y) is tuple and len(x) == len(y) and all(agrees(a, b, flip) for a, b in zip(x, y))
    return x == "poison" or (x ^ 1 if flip else x) == y


def veto(providers, old, new, flip=False):
    """Return (agrees, witness) from the first bank with a sample of both values. `flip` is the view `not`."""
    for bank in providers or ():
        a, b = bank["old"].get(old), bank["new"].get(new)
        if a is None or b is None or not (rows := common(a, b)):
            continue
        for k, x, y in rows:
            if not agrees(x, y, flip):
                return False, dict(sample=k, oldValue=str(x), newValue=str(y), source=bank["source"])
        return True, dict(source=bank["source"])
    return None, None


def discover(plan, regions, old, new, contract, budget, providers=None, hints=None):
    """Derive direct relations from sources, consumers and loop headers.

    `plan` carries the document and the context node map.
    """
    doc = plan.doc
    boundaries, attempts, cuts = {}, [], port_cuts(doc)

    def boundary(name):
        return boundaries.setdefault(name, dict(id=name, requires=[], offers=[], candidates=[], frame=[],
                                                progress=[], gaps=[]))

    for r in regions:
        for out, need in zip(r["exits"][0]["outputs"], required(cuts, r), strict=True):
            site = boundary(need["boundaryId"])
            site["requires"].append(need)
            good, witness = veto(providers, out["old"], out["new"], cuts[out["id"]][1] == "not")
            if good:
                site["candidates"].append(row(r["id"], need["boundaryId"], out["id"], out["type"], need["relation"],
                                              "data", [witness]))
            elif good is False:
                attempts.append(dict(failure="need-weaker-interface", at=out["id"], region=r["id"],
                                     witness=witness))
                site["gaps"].append(dict(name="need-weaker-interface", port=out["id"]))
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
    for text in hints or ():
        # A hint is a disposable candidate, with the same duty of proof.
        boundary(text["boundaryId"])["candidates"].append(dict(text, source="hint", status="unresolved"))
    records = loop_records(old, new, doc, pairs_of(plan.context, old, new))
    duties = obligations(records, doc, old, new, regions, contract["conclusion"])
    found = schema.stamp("RelationSet/v1", alignmentHash=digest(doc), regionIds=[r["id"] for r in regions],
                       boundaries=[boundaries[k] for k in sorted(boundaries)], obligations=duties)
    return found, attempts

