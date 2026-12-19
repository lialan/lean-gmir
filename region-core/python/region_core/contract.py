"""Freeze what two programs must agree on before any search starts."""
from . import schema
from .canon import digest, require
from .graph.relate import exit_form

DIRECTION = "new_refines_old"
RETURNS = "source_returns_implies_target_returns"
TOTAL = "total_on_admissible_inputs"


def build(old, new, profiles, semantic_profile, *, conclusion=RETURNS):
    """Derive inputs and ordered observations from both graphs."""
    inputs = []
    for loc, ty in sorted({**new.locations, **old.locations}.items()):
        used = [("entry/" + loc) in g.lookup and bool(uses_entry(g, loc)) for g in (old, new)]
        if any(used):
            for g in (old, new):
                require(g.locations.get(loc, ty) == ty, "entry input type " + loc)
            inputs.append(dict(slot=len(inputs), location=loc, type=ty,
                               old="entry/" + loc if used[0] else None, new="entry/" + loc if used[1] else None))
    require(len(old.exits) == len(new.exits), "observation exits")
    observations = []
    for k, (x, y) in enumerate(zip(old.exits, new.exits)):
        require([(o["slot"], o["type"]) for o in x["observes"]] == [(o["slot"], o["type"]) for o in y["observes"]],
                "observations")
        require(exit_form(old, x) == exit_form(new, y), "observations use different places")
        observations += [dict(exit=k, slot=o["slot"], type=o["type"], old=o["read"], new=p["read"])
                         for o, p in zip(x["observes"], y["observes"])]
    require(observations, "no observable output")
    return schema.stamp("ComparisonContract/v1", direction=DIRECTION, conclusion=conclusion,
                        semanticProfile=semantic_profile, admissible="all", entry=dict(inputs=inputs),
                        observations=observations, events=[],
                        profiles=dict(old=digest(profiles[0]), new=digest(profiles[1])),
                        graphs=dict(old=old.digest, new=new.digest))


def uses_entry(g, loc):
    v = g.lookup["entry/" + loc]
    return g.uses[v] or any(v in t.values() for t in g.incoming.values()) or any(
        c and c[0] == v for c in g.conditions) or any(v == w for rows in g.observed for _, w in rows or ())
