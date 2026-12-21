"""Semantic Alignment: which positions synchronize and which values pair up.

The output asserts no relation. Relation Discovery is a separate module and
neither module imports the other.
"""
from ..canon import local_id  # noqa: F401
from ..graph.ports import joints_of
from ..graph.relate import pairs_of
from . import control, matching
from .plan import Plan, build, finish, validate


def align(old, new, contract, seeds, budget, providers=None, hints=None):
    """Return up to `maxAlignments` plans, best first.

    `seeds` narrows nothing: an incomplete seed list cannot hide a change.
    `providers` supply data for ranking. `hints` are disposable.
    """
    from ..canon import digest
    contract_hash = digest(contract)
    if seeds is not None and seeds["graphs"] != dict(old=old.digest, new=new.digest):
        from ..canon import RegionError
        raise RegionError("seeds belong to other graphs")
    limit = budget["maxAlignments"]
    shapes, found, truncated = control.candidates(old, new, budget["maxCandidatePlans"] or 16)
    jobs = []
    for flips in found:
        flips["oldChain"], flips["newChain"] = shapes[0].chain, shapes[1].chain
        jobs.append((flips, 0, False))
    plans, seen, k = [], set(), 0
    while k < len(jobs):
        if len(plans) >= limit:
            truncated = True
            break
        flow, alternative, strict = jobs[k]
        k += 1
        short = (hints or {}).get("short", hash)
        result = matching.match(old, new, flow, providers=providers, alternative=alternative, short=short, strict=strict)
        if result["forced"] and not strict:
            # A plan without the vetoed pairs has larger regions.
            jobs.append((flow, alternative, True))
        if not alternative and not strict:
            # Each tied phi choice gives one more plan to try later.
            jobs.extend((flow, j + 1, False) for j, x in enumerate(result["ambiguous"]) if x[0] == "phi")
        others = [dict(kind=kind, at=new.name(x) if kind == "phi" else new.instrs[x]["id"],
                       options=len(rest) if isinstance(rest, list) else rest)
                  for kind, x, rest in result["ambiguous"]]
        others += [dict(kind="branch", at=new.blocks[flow["pairs"][b]], options=2) for b in flow["choices"]]
        plan = build(old, new, contract_hash, shapes, flow, result, alternatives=others, truncated=False)
        if plan.doc["id"] not in seen:
            seen.add(plan.doc["id"])
            plans.append(plan)
    plans.sort(key=lambda p: len(p.doc["gaps"]))
    if truncated or len(plans) > 1:
        for p in plans:
            p.doc["truncated"] = truncated
            del p.doc["id"]
            p.doc["id"] = local_id(p.doc)
    return plans


def replan(plan, old, new, release=(), joints=()):
    """Move context pairs into the changed part, or cut the changed part at `joints`, at the planner's request."""
    release = {tuple(p) for p in release}
    pairs = pairs_of(plan.context, old, new)
    kept = [p for p in pairs if p not in release]
    doc = plan.doc
    gaps = [g for g in doc["gaps"] if g["name"] != "uncovered-route"]
    rows = [[old.instrs[a]["id"], new.instrs[b]["id"]] for a, b in sorted(release)]
    new_doc, context = finish(old, new, doc["contractHash"], kept,
                              [c for c in doc["cuts"] if c["kind"] == "control"], doc["arcs"], gaps,
                              dict(alternatives=doc["alternatives"], truncated=doc["truncated"],
                                   parent=doc["id"], expansions=doc["expansions"] + rows),
                              joints_of(doc) | set(joints))
    return Plan(new_doc, context, plan.stats, plan.vetoes)


__all__ = ["Plan", "align", "replan", "validate"]
