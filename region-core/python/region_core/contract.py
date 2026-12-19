"""Freeze what two programs must agree on before any search starts."""
from . import schema
from .canon import digest, require
from .graph.relate import exit_form

DIRECTION = "new_refines_old"
RETURNS = "source_returns_implies_target_returns"
TOTAL = "total_on_admissible_inputs"


# Fields that must agree before both functions run on one machine.
MACHINE = ("targetId", "isaRevision", "waveSize", "features", "abi", "model", "semantics", "modelPin")


def target(profiles):
    """Compare the machines of both sides. A local statement needs neither.

    `different` blocks each claim about the instance on a machine. `open`
    means that a profile leaves something out or contradicts itself.
    """
    old, new = profiles
    differs = [k for k in MACHINE if old.get(k) != new.get(k)]
    differs += ["provenance." + k for k in ("layout", "opcodeTable")
                if old.get("provenance", {}).get(k) != new.get("provenance", {}).get(k)]
    gaps = sorted({x for p in profiles for x in p.get("gaps", ())})
    return dict(status="different" if differs else "open" if gaps else "same", differs=differs, gaps=gaps,
                statements="target-independent")


def target_gaps(contract):
    """Coverage gaps that follow from the two machines."""
    found = contract["target"]
    names = (["target-mismatch"] if found["status"] == "different" else []) + (
        ["contradictory-target"] if any(x.startswith("contradictory ") for x in found["gaps"]) else [])
    return [dict(name=x, old=None, new=None, blocks="instance") for x in names]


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
    require(conclusion in (RETURNS, TOTAL), "contract.conclusion")
    # `admissible` is a conjunction of conditions on the entry state. The empty one admits each
    # state. The total conclusion holds on the entry states where each input is defined.
    admissible = {"and": [] if conclusion == RETURNS else [dict(defined=x["slot"]) for x in inputs]}
    return schema.stamp("ComparisonContract/v1", direction=DIRECTION, conclusion=conclusion,
                        semanticProfile=semantic_profile, admissible=admissible, entry=dict(inputs=inputs),
                        observations=observations, events=[],
                        profiles=dict(old=digest(profiles[0]), new=digest(profiles[1])),
                        target=target(profiles), graphs=dict(old=old.digest, new=new.digest))


def uses_entry(g, loc):
    v = g.lookup["entry/" + loc]
    return g.uses[v] or any(v in t.values() for t in g.incoming.values()) or any(
        c and c[0] == v for c in g.conditions) or any(v == w for rows in g.observed for _, w in rows or ())
