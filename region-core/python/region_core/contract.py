"""Freeze what two programs must agree on before any search starts."""
from . import profiles as semantics, schema
from .canon import digest, require
from .graph.relate import exit_form
from .storage import shared_inputs

DIRECTION = "new_refines_old"
# The theorem `BehaviorRefines` (docs/phase26/refinement.md). Evidence of the retired label
# `source_returns_implies_target_returns` does not state it, and the schema rejects that label.
REFINES = "behavioral_refinement"
TOTAL = "total_on_admissible_inputs"


# Fields that must agree before both functions run on one machine.
MACHINE = ("targetId", "isaRevision", "waveSize", "features", "abi", "model", "semantics", "modelPin")


def target(profiles, resolved=None):
    """Compare machines independently of which operations use their models.

    `different` blocks each claim about the instance on a machine. `open`
    means that a profile leaves something out or contradicts itself.
    """
    old, new = profiles
    differs = [k for k in MACHINE if old.get(k) != new.get(k)]
    # `provenance.machine` is the complete description that the pinned llvm-dis prints: the triple, the
    # data layout, each module flag and the function header with each attribute. Strict replay builds
    # each profile again from the raw snapshot.
    differs += ["provenance." + k for k in ("layout", "opcodeTable", "machine")
                if old.get("provenance", {}).get(k) != new.get("provenance", {}).get(k)]
    gaps = sorted({x for p in profiles for x in p.get("gaps", ())})
    return dict(status="different" if differs else "open" if gaps else "same", differs=differs, gaps=gaps,
                statements=semantics.statements(resolved) if resolved else "target-independent")


def register_overlap(contract):
    """Two entry registers of the contract that share storage, or None. They are not independent inputs.

    `overlapping` of one graph sees only one side. Here the old side can read `$vgpr2_vgpr3` and the
    new side `$vgpr2`. The contract has one free value for each name, so it has entry states that no machine has. A
    counterexample from such a state is no counterexample, and the two functions do not start from one state.
    """
    inputs = contract["entry"]["inputs"]
    return shared_inputs(*({x["location"] for x in inputs if x[side]} for side in ("old", "new")))


def target_gaps(contract):
    """Coverage gaps that follow from the two machines and their entry registers.

    Each one blocks each function claim, a proof and a refutation alike: the
    contract compares two functions on one machine, from one entry state. A local statement has no
    machine, so its certificate stays valid. A side without a known machine has
    no profile and no contract: build_profile raises `target-unknown`.

    Strict replay reads the gaps from the recorded contract, which it also builds again. So evidence from
    before one of these rules fails.
    """
    found = contract["targetCompatibility"]
    names = (["target-mismatch"] if found["status"] == "different" else []) + (
        ["contradictory-target"] if any(x.startswith("contradictory ") for x in found["gaps"]) else []) + (
        ["register-overlap"] if register_overlap(contract) else [])
    return [dict(name=x, old=None, new=None, blocks="instance") for x in names]


def hidden_change(contract, graphs):
    """The gap that equal programs hide, or None. `graphs` has the two graph documents.

    The machine is a part of the meaning of an instruction with an unknown effect, for example of an addition in another
    denormal mode. So the text "no change" is wrong for two machines, also if each instruction is the same.
    """
    open_effects = any((ins["effects"] or {}).get("unknowns") for g in graphs for ins in g["instrs"])
    return next((g["name"] for g in target_gaps(contract)), None) if open_effects else None


# Capture trust of a patch that changes how a dump reads (MIRPrinter, MIParser, opcode tables).
UNTRUSTED_CAPTURE = "pr-modified-format-or-opcodes"
TRUSTED_CAPTURE = "local-files"
# A change to a file whose path has one of these parts can change how every later snapshot reads.
SENSITIVE = ("MIRPrinter", "MIParser", "MachineVerifier", "LowLevelType", "GenericOpcodes.td", "TargetOpcodes.def")
# Stands for the paths of a patch that the reader cannot list. It counts as a sensitive path.
UNREADABLE_PATCH = "(the paths of the patch are not readable)"


def sensitive(paths):
    """The paths of a patch that can change the printed form or the opcode set, sorted."""
    return sorted({p for p in paths if p == UNREADABLE_PATCH or any(s in p for s in SENSITIVE)})


def capture_trust(paths):
    """The trust record of a capture. The sensitive paths are its only source.

    Generation writes this record, and strict replay computes it again from the
    recorded paths and rejects a capture whose record differs.
    """
    paths = sensitive(paths)
    return dict(capture=UNTRUSTED_CAPTURE if paths else TRUSTED_CAPTURE, **(dict(paths=paths) if paths else {}))


def trust_problem(capture):
    """None if the trust record of `capture` is the one that its paths give, else the difference."""
    trust = capture["trust"]
    recorded = dict(capture=trust.get("capture"), **({"paths": trust["paths"]} if "paths" in trust else {}))
    expected = capture_trust(trust.get("paths", ()))
    return None if recorded == expected else f"trust {recorded} is not {expected}"


# Compiler options that replace a target setting of the IR module (AMDGPUOptions.td: amdgpu-xnack and
# amdgpu-sramecc win over the module flags in GCNTargetMachine::getTargetIDSettingFromModuleFlag).
TARGET_OVERRIDES = ("amdgpu-xnack", "amdgpu-sramecc")


def capture_gaps(capture):
    """Reasons that a capture supports no function claim, proved or refuted.

    The snapshots of a capture whose dump format may have changed do not show
    the compiled functions. A recorded command that overrides a target setting
    makes the machine of a snapshot differ from the machine that its IR states.
    Generation and strict replay read this one rule.
    """
    overridden = any(word.lstrip("-").partition("=")[0] in TARGET_OVERRIDES
                     for run in capture.get("argv", ()) for word in run if word.startswith("-"))
    trust = capture["trust"]
    untrusted = trust_problem(capture) or capture_trust(trust.get("paths", ()))["capture"] != TRUSTED_CAPTURE
    return (["untrusted-capture"] if untrusted else []) + (["target-override"] if overridden else [])


def observes_memory(contract):
    """Each memory effect of the pair has a model, and the claim is also about the final memory."""
    return "observed" in contract.get("memory", {})


def memory_gaps(contract):
    """Coverage gaps of a pair with a memory effect without a model. Each one blocks each function claim in strict replay.

    The contract already names the memory model, the execution scope and the interference assumption. The function
    theorem with memory needs the observation of the memory. The adapter gives it only if each effect has a model.
    A pair that only calculates addresses has the memory part too, because the part has the widths and the null values.
    It has no access, so this rule does not block it.
    """
    if "memory" not in contract:
        return []
    accesses = contract["memory"].get("accesses")
    return [] if accesses == "none" or accesses == "modeled" and observes_memory(contract) else ["memory-semantics"]


def origin(location):
    """Only ordinary physical locations (including projected lanes) have frozen entry bits."""
    if location.startswith("$object."):
        return "synthetic"
    if location.startswith("$"):
        return "physicalLiveIn"
    return "virtualLiveIn"


def interface(old, new, *, conclusion=REFINES, memory=None, placement=None):
    """Derive inputs and ordered observations from both graphs.

    `memory` is the memory part that the adapter derives from both graphs and both profiles, or None if neither
    side has a memory effect or a pointer. This module does not interpret it: it binds it to the digest of the contract.
    With `observed` the part is an observation of its own, so a function without a register result has a contract. A
    pair with neither has none, and the part comes from both graphs, so no side can remove it.
    `placement` has the names of the assumptions about the addresses of objects, or it is None if no side reads one.
    """
    inputs = []
    for loc, ty in sorted({**new.locations, **old.locations}.items()):
        used = [("entry/" + loc) in g.lookup and bool(uses_entry(g, loc)) for g in (old, new)]
        if any(used):
            for g in (old, new):
                require(g.locations.get(loc, ty) == ty, "entry input type " + loc)
            origins = {g.entry_origins[loc] if hasattr(g, "entry_origins") else origin(loc)
                       for g, reads in zip((old, new), used) if reads}
            require(None not in origins and len(origins) == 1, "missing or conflicting live-in declaration: " + loc)
            inputs.append(dict(slot=len(inputs), location=loc, type=ty, origin=origins.pop(),
                               old="entry/" + loc if used[0] else None, new="entry/" + loc if used[1] else None))
    require(len(old.exits) == len(new.exits), "observation exits")
    observations = []
    for k, (x, y) in enumerate(zip(old.exits, new.exits)):
        require([(o["slot"], o["type"]) for o in x["observes"]] == [(o["slot"], o["type"]) for o in y["observes"]],
                "observations")
        require(exit_form(old, x) == exit_form(new, y), "observations use different places")
        observations += [dict(exit=k, slot=o["slot"], type=o["type"], old=o["read"], new=p["read"])
                         for o, p in zip(x["observes"], y["observes"])]
    require(memory is None or type(memory) is dict and memory and memory.get("observed", True), "contract.memory")
    require(observations or memory and memory.get("observed"), "no observable output")
    require(conclusion in (REFINES, TOTAL), "contract.conclusion")
    # The profile constrains physical inputs on either side. Total additionally requires
    # all remaining inputs to be defined and the source to return.
    admissible = {"and": [dict(defined=x["slot"]) for x in inputs
                          if x["origin"] == "physicalLiveIn" or conclusion == TOTAL]}
    return dict(direction=DIRECTION, conclusion=conclusion, admissible=admissible, entry=dict(inputs=inputs),
                observations=observations, events=[], graphs=dict(old=old.digest, new=new.digest),
                **{k: v for k, v in dict(memory=memory, placement=placement).items() if v is not None})


def build(old, new, profiles, semantic_profile, *, conclusion=REFINES, memory=None, placement=None, requested="auto"):
    """Freeze the adapter's reviewed semantics before alignment or search."""
    fields = interface(old, new, conclusion=conclusion, memory=memory, placement=placement)
    for profile in profiles:
        schema.check(profile, "TargetProfile/v1")
    extensions = []
    available = old.available_extensions
    for graph, profile in zip((old, new), profiles, strict=True):
        require(graph.available_extensions == available, "contract: conflicting model inventories")
        required = semantics.dependencies(graph.instrs)
        require(required == graph.extensions, "contract: missing semantic dependency in graph")
        require(all(set(x["requiredCapabilities"]) <= set(profile["capabilities"]) for x in required),
                "contract: missing semantic dependency in target profile")
        extensions.append(required)
    resolved = semantics.resolve([p["representation"] for p in profiles], memory is not None, requested,
                                 available=available, extensions=extensions)
    require(semantic_profile == resolved["semanticProfile"], "contract.semanticProfile: unreviewed model")
    kind = "loop" if old.loops or new.loops or old.irreducible or new.irreducible else (
        "acyclic-cfg" if len(old.blocks) > 1 or len(new.blocks) > 1 else "expression")
    # Full target documents include the ABI, layout, opcode table, model versions and provenance.
    machines = {k: {f: p[f] for f in ("targetId", "waveSize", "abi", "modelPin", "observationRule")}
                for k, p in zip(("old", "new"), profiles)}
    return schema.stamp("ComparisonContract/v3", **fields, **resolved, machines=machines,
                        fragment=dict(kind=kind, memory=memory is not None),
                        profiles=dict(old=digest(profiles[0]), new=digest(profiles[1])),
                        targetCompatibility=target(profiles, resolved))


# Only a refutation needs this one: it shows one place of a symbol, and a linker must be able to select it.
RELOCATION = "symbol-can-have-each-aligned-address"


# The rule `copies` of the memory model, for a pair with a copy of more than one byte.
COPIED = "memory-copies:partly-undefined-source-undefines-destination"
# The rule `constants` of the memory model, for a pair that reads space 4 and writes space 0 or 1.
CONSTANT = "memory-constants:space-4-is-not-written-through-space-0-or-1"


def assumptions(contract, ends=None):
    """The named assumptions of a result under `contract`. `ends` names the ending of each side of a refutation.

    The report and strict replay show this list for each function claim. All names except the last one are in the
    contract, thus also in its digest.

    LLVM may treat silent divergence as undefined behavior (`mustprogress`).
    The contract keeps it defined. Only a refutation from a source that
    diverges depends on this choice.
    """
    memory = contract.get("memory", {})
    named = [f"memory-{k}:{memory[k]}" for k in ("interference", "bytes")] if memory.get("accesses", "none") != "none" else []
    if ends and memory.get("readExtent"):
        named.append("memory-readExtent:" + memory["readExtent"])
    named += [COPIED] if memory.get("copied") else []
    named += [CONSTANT] if memory.get("constantRead") else []
    named += [x for x in contract.get("placement", ()) if ends or x != RELOCATION]
    if any(x["origin"] == "physicalLiveIn" for x in contract.get("entry", {}).get("inputs", [])):
        named.append("entry:" + contract["entryPolicy"])
    return named + (["source-divergence-is-defined"] if ends and ends["old"]["kind"] == "diverges" else [])


def uses_entry(g, loc):
    v = g.lookup["entry/" + loc]
    return g.uses[v] or any(v in t.values() for t in g.incoming.values()) or any(
        c and c[0] == v for c in g.conditions) or any(v == w for rows in g.observed for _, w in rows or ())
