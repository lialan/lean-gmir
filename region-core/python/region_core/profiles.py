"""Reviewed comparison profiles. Resolution never depends on a proof plan."""
import re

from .canon import digest, require

GMIR = "gmir-v1"
MEMORY = "sequential-memory-v3"
SELECTED = ("gmir-to-machine", "machine")
REQUESTS = ("auto", GMIR, *SELECTED)
STAGE_FLAGS = ("isSSA", "legalized", "regBankSelected", "selected", "failedISel")


def representation(flags, *, selected=False):
    """Recognize a pipeline stage from a complete property set on one side."""
    require(isinstance(flags, dict), "missing stage")
    for key in STAGE_FLAGS:
        require(flags.get(key) is not None, "missing stage field " + key)
        require(type(flags[key]) is bool, "invalid stage field " + key)
    require(flags["isSSA"], "unsupported stage: expected SSA machine code")
    require(not flags["failedISel"], "unsupported stage: failedISel")
    if selected:
        require(flags["selected"] and flags["legalized"] and flags["regBankSelected"],
                "unsupported stage: expected legalized, bank-selected, selected SSA")
        return dict(kind="selected-mir", registerBanks="none", stage=flags)
    require(not flags["selected"], "unsupported selection stage: selected MIR")
    require(not flags["regBankSelected"] or flags["legalized"],
            "conflicting stage: regBankSelected without legalized")
    return dict(kind="gmir", registerBanks="ignored", stage=flags)


def profile_name(memory, suffix="+" + MEMORY):
    """An adapter may supply its model identifier, but cannot register a new one."""
    require(not memory or suffix == "+" + MEMORY, "contract.semanticProfile: unreviewed memory model")
    return GMIR + (suffix if memory else "")


def base(representations, memory, requested="auto"):
    """Resolve both ends together. Explicit requests must satisfy the same checks."""
    require(requested in REQUESTS, "unsupported semantic profile " + str(requested))
    require(len(representations) == 2, "expected two representations")
    for side, rep in zip(("source", "target"), representations):
        require(isinstance(rep, dict) and rep == representation(rep.get("stage"), selected=rep.get("kind") == "selected-mir"),
                "unsupported representation on " + side)
    semantics = dict(version=GMIR, values="bits-or-poison", registers="shared-defined-physical-entry",
                     undef="instruction-choice", floatingPoint="gmir-fp-v1", memory=MEMORY,
                     implicitState="explicitly-modeled-only")
    old, new = (r["kind"] for r in representations)
    if new == "selected-mir":
        kind = "machine" if old == new else "gmir-to-machine"
        require(requested in ("auto", kind) and not memory, "unsupported semantic profile for " + kind)
        concrete = dict(version="selected-v1", values="bits", registers="shared-defined-physical-entry",
                        undef="refused", floatingPoint="preserved", memory="unchanged", implicitState="explicit-frame")
        return dict(source=dict(representation=representations[0], semantics=concrete if old == new else semantics),
                    target=dict(representation=representations[1], semantics=concrete),
                    semanticProfile=kind + "-v1", entryPolicy="shared-defined-physical-v1",
                    memoryModel="unchanged-frame-v1", relation="behavioral-refinement", executionScope="single-wave",
                    registerMapping="physical-copy-boundary-v1", observationPolicy="return-and-frame-v1")
    require(old == "gmir" and requested in ("auto", GMIR), "unsupported semantic profile for target stage gmir")
    return dict(source=dict(representation=representations[0], semantics=semantics),
                target=dict(representation=representations[1], semantics=semantics.copy()),
                semanticProfile=profile_name(memory),
                entryPolicy="gmir-entry-v2", memoryModel=MEMORY,
                relation="behavioral-refinement", executionScope="single-wave",
                registerMapping="shared-location-and-type", observationPolicy="ordered-exits-and-events-v1")


def combine(groups):
    """Canonical union. An operation has one owner and an ID has one model."""
    models, used, owners = {}, {}, {}
    for group in groups:
        names = [x["id"] for x in group]
        require(names == sorted(set(names)), "contract.semanticExtensions: duplicate or unordered models")
        for item in group:
            name = item["id"]
            require(re.fullmatch(r"[a-z][a-z0-9-]*", name) and type(item["version"]) is int and item["version"] > 0
                    and re.fullmatch(r"[0-9a-f]{64}", item["modelDigest"]), "contract.semanticExtensions: model identity")
            for field in ("requiredCapabilities", "operations"):
                values = item[field]
                pattern = r"[A-Z][A-Z0-9_]*" if field == "operations" else r"[a-z][a-z0-9-]*"
                require(values and values == sorted(set(values)) and all(re.fullmatch(pattern, v) for v in values),
                        "contract.semanticExtensions: " + field)
            model = {k: v for k, v in item.items() if k != "operations"}
            require(models.setdefault(name, model) == model, "contract.semanticExtensions: conflicting model " + name)
            for op in item["operations"]:
                require(owners.setdefault(op, name) == name, "contract.semanticExtensions: conflicting owner " + op)
            used.setdefault(name, set()).update(item["operations"])
    return [dict(models[name], operations=sorted(used[name])) for name in sorted(models)]


def dependencies(instructions):
    """Include each original operation once, even if several derived nodes use it."""
    groups = []
    for ins in instructions:
        if origin := ins.get("semanticOrigin"):
            require(origin["instruction"] and origin["model"]["operations"] == [origin["opcode"]],
                    "contract: inconsistent semantic origin")
            groups.append([origin["model"]])
    return combine(groups)


def local_extensions(region):
    return combine(region[k]["semanticExtensions"] for k in ("source", "target"))


def resolve(representations, memory, requested="auto", *, available=(), extensions=((), ())):
    result = base(representations, memory, requested)
    require(len(extensions) == 2, "expected two endpoint dependencies")
    for side, required in zip(("source", "target"), extensions):
        require(not required or result[side]["semantics"]["version"] == GMIR,
                "contract." + side + ": incompatible extension base")
        result[side]["semanticExtensions"] = list(required)
    required = combine(extensions)
    require(combine((available, required)) == list(available), "contract: missing semantic dependency")
    return dict(result, availableExtensions=list(available), semanticExtensions=required)


def statements(resolved):
    uses_target = resolved["semanticExtensions"] or any(
        resolved[side]["semantics"]["version"] == "selected-v1" for side in ("source", "target"))
    return "target-specific" if uses_target else "target-independent"


def check(doc):
    """Check internal consistency. Replay also derives all requirements from the snapshots."""
    require(doc["fragment"]["memory"] == ("memory" in doc), "contract: other parts: memory")
    sides = ("source", "target")
    reps = [doc[k]["representation"] for k in sides]
    if doc["schema"] == "ComparisonContract/v2":
        # Only for inspecting historical documents with their original schema.
        expected = base(reps, "memory" in doc)
        label = "target-specific" if reps[1]["kind"] == "selected-mir" else "target-independent"
    else:
        expected = resolve(reps, "memory" in doc, available=doc["availableExtensions"],
                           extensions=[doc[k]["semanticExtensions"] for k in sides])
        require(doc["semanticExtensions"] == expected["semanticExtensions"],
                "contract.semanticExtensions: missing semantic dependency or unexpected declaration")
        label = statements(expected)
    for key, value in expected.items():
        require(doc[key] == value, "contract." + key + ": unsupported profile combination")
    require(doc["targetCompatibility"]["statements"] == label, "contract.targetCompatibility.statements")


def cache_domain(contract):
    """All dependencies of a local theorem apart from its own statement and checker.

    A local statement supplies its own program and hypotheses. Graph positions
    and the choice of proof strategy belong to the enclosing instance.
    """
    # A target expansion also binds its original instruction and checked lowering.
    # These are in the graph, even when the resulting generic statement is identical.
    if contract.get("semanticExtensions"):
        return digest(contract)
    return digest({k: v for k, v in contract.items() if k not in ("graphs", "fragment")})


def summary(contract):
    """The same fields for a generated claim and its independently rebuilt replay."""
    fields = ("source", "target", "availableExtensions", "semanticExtensions",
              "targetCompatibility", "semanticProfile", "fragment", "relation",
              "entryPolicy", "memoryModel", "executionScope", "registerMapping", "observationPolicy",
              "machines", "direction", "conclusion", "entry", "admissible", "observations", "events", "profiles")
    return dict(contractHash=digest(contract), **{k: contract[k] for k in fields})
