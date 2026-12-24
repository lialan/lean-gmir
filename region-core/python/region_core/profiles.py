"""Reviewed comparison profiles. Resolution never depends on a proof plan."""
from .canon import digest, require

GMIR = "gmir-v1"
MEMORY = "sequential-memory-v3"
REQUESTS = ("auto", GMIR)
STAGE_FLAGS = ("isSSA", "legalized", "regBankSelected", "selected", "failedISel")


def representation(flags):
    """Recognize a pipeline stage from a complete property set on one side."""
    require(isinstance(flags, dict), "missing stage")
    for key in STAGE_FLAGS:
        require(flags.get(key) is not None, "missing stage field " + key)
        require(type(flags[key]) is bool, "invalid stage field " + key)
    require(flags["isSSA"], "unsupported stage: expected SSA machine code")
    require(not flags["failedISel"], "unsupported stage: failedISel")
    require(not flags["selected"], "unsupported selection stage: selected MIR")
    require(not flags["regBankSelected"] or flags["legalized"],
            "conflicting stage: regBankSelected without legalized")
    return dict(kind="gmir", registerBanks="ignored", stage=flags)


def profile_name(memory, suffix="+" + MEMORY):
    """An adapter may supply its model identifier, but cannot register a new one."""
    require(not memory or suffix == "+" + MEMORY, "contract.semanticProfile: unreviewed memory model")
    return GMIR + (suffix if memory else "")


def resolve(representations, memory, requested="auto"):
    """Resolve both ends together. Explicit requests must satisfy the same checks."""
    require(requested in REQUESTS, "unsupported semantic profile " + str(requested))
    require(len(representations) == 2, "expected two representations")
    for side, rep in zip(("source", "target"), representations):
        require(isinstance(rep, dict) and rep == representation(rep.get("stage")),
                "unsupported representation on " + side)
    # A register at entry can still carry poison in this revision.
    semantics = dict(version=GMIR, values="bits-or-poison", registers="shared-entry",
                     undef="instruction-choice", floatingPoint="gmir-fp-v1", memory=MEMORY,
                     implicitState="explicitly-modeled-only")
    return dict(source=dict(representation=representations[0], semantics=semantics),
                target=dict(representation=representations[1], semantics=semantics.copy()),
                semanticProfile=profile_name(memory),
                entryPolicy="gmir-entry-v1", memoryModel=MEMORY,
                relation="behavioral-refinement", executionScope="single-wave",
                registerMapping="shared-location-and-type", observationPolicy="ordered-exits-and-events-v1")


def check(doc):
    """Check the closed combination even when no snapshot is available."""
    require(doc["fragment"]["memory"] == ("memory" in doc), "contract: other parts: memory")
    expected = resolve([doc[k]["representation"] for k in ("source", "target")], "memory" in doc)
    for key, value in expected.items():
        require(doc[key] == value, "contract." + key + ": unsupported profile combination")


def cache_domain(contract):
    """All dependencies of a local theorem apart from its own statement and checker.

    A local statement supplies its own program and hypotheses. Graph positions
    and the choice of proof strategy belong to the enclosing instance.
    """
    return digest({k: v for k, v in contract.items() if k not in ("graphs", "fragment")})


def summary(contract):
    """The same fields for a generated claim and its independently rebuilt replay."""
    fields = ("source", "target", "targetCompatibility", "semanticProfile", "fragment", "relation",
              "entryPolicy", "memoryModel", "executionScope", "registerMapping", "observationPolicy",
              "machines", "direction", "conclusion", "entry", "admissible", "observations", "events", "profiles")
    return dict(contractHash=digest(contract), **{k: contract[k] for k in fields})
