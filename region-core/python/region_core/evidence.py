"""Evidence files, their digests and the per-pair manifest."""
from pathlib import Path
import re

from . import schema
from .canon import canonical, digest, loads, require

HASHED = ("id", "profile", "direction", "contractHash", "alignmentHash", "boundaryIds", "source", "target",
          "entry", "exits", "frame", "effects", "constraints", "control", "gaps")


def region_hash(region):
    body = {k: region[k] for k in HASHED}
    body["control"] = dict(body["control"], loops=[
        {k: v for k, v in x.items() if k not in ("invariantCandidate", "rankCandidate")}
        for x in body["control"]["loops"]])
    return digest(body)


LIMITS = dict(inputs=16, outputs=64, instructionsPerSide=64, nodes=64, bytes=65536)
FILES = {"captureHash": "capture.json", "contractHash": "contract.json", "alignmentHash": "alignment.json",
         "coverageHash": "coverage.json", "relationHash": "relations.json", "instancesHash": "instances.json",
         "compositionHash": "composition.json", "functionHash": "function.json", "refutationHash": "refutation.json",
         "memoryHash": "memory.json"}


def budget(**changes):
    doc = schema.stamp("Budget/v1", maxAlignments=4, maxRelationSets=8, maxExpansions=2, differentialInputs=64,
                       maxVisitedNodes=None, maxCandidatePlans=None, wallMs=None, limits=dict(LIMITS))
    limits = changes.pop("limits", {})
    require(set(changes) <= set(doc) and set(limits) <= set(LIMITS), "budget field")
    require(all(v <= LIMITS[k] for k, v in limits.items()), "budget limits exceed the verifier")
    doc.update(changes)
    doc["limits"].update(limits)
    return schema.check(doc, "Budget/v1")


def manifest(files, regions, certificates, *, search_deps, checker_deps, used_budget, trust, identity):
    """Bind every evidence file of one function pair.

    `files` maps a name to its document. A stage that never ran has no file
    and its digest is null.
    """
    def hashed(name):
        return digest(files[name]) if name in files else None
    memory = files.get("contract.json", {}).get("memory")
    return schema.stamp(
        "EvidenceManifest/v1", identity=identity,
        profileHashes={s: hashed(f"profile.{s}.json") for s in ("old", "new")},
        graphs={s: hashed(f"graph.{s}.json") for s in ("old", "new")},
        regionHashes=[region_hash(r) for r in regions], regionsHash=hashed("regions.json"),
        proofRoot=proof_root(files["proof-plan.json"], certificates) if "proof-plan.json" in files else None,
        protocols={k: f"{v['schema']}#{v['revision']}" for k, v in sorted(files.items())},
        # The memory model of the claim. Null says that the pair has no memory contract, and not that it has no memory effect.
        memoryModel=digest(memory) if memory else None,
        searchDeps=search_deps, checkerDeps=checker_deps, budget=used_budget, trust=trust,
        **{k: hashed(name) for k, name in FILES.items()})


OWN = {"planned", "float"}     # Steps that do not use the certificate of a region.


def steps(block, at):
    """Each step of a block with its place. A block of a memory composition can end with two cases. Each case has steps of its own."""
    for k, s in enumerate(block["steps"]):
        yield [*at, k], s
    for k, case in enumerate(("same", "apart") if "cases" in block else ()):
        yield from steps(block["cases"][case]["chain"], [*at, len(block["steps"]), k])


def planned(composition):
    """The certificates of the steps `planned`, each with its places `[block, step]`.

    No region record names them, so the composition does. A composition with such a step
    uses no certificate of a region. A step `certified` of a memory composition is of the same kind:
    the theorem uses this certificate, and a region without such a step is no premise. Its place has more numbers if it is in a case.
    """
    places, kinds = {}, set()
    for b, block in enumerate((composition or {}).get("blocks", ())):
        for at, s in steps(block, [b]):
            kinds.add(kind := s.get("kind", s.get("rule")) if type(s) is dict else None)
            if kind in ("planned", "certified"):
                name = s.get("certificate")
                require(type(name) is str and re.fullmatch("[0-9a-f]{64}\\.gmir", name),
                        "composition planned certificate name")
                places.setdefault(name, []).append(at)
    require("region" not in kinds or not kinds & OWN, "composition mixes planned steps and region certificates")
    return dict(sorted(places.items()))


def alone(composition):
    """The composition has a step with its own rule or statement, so its theorem rests on no region record.
    A memory composition never uses such a record. It names each certificate that it uses, and it can have none.

    Lean checks that the steps cover both functions. `planned` refuses such a step beside the certificate of a region,
    and `contextual` refuses it beside a contextual certificate.
    """
    composition = composition or {}
    return composition.get("schema") == "MemoryComposition/v1" or any(
        type(s) is dict and s.get("kind") in OWN for block in composition.get("blocks", ()) for s in block["steps"])


def contextual(composition):
    """The contextual statement of each region that the theorem proves with facts, by region.

    The theorem uses its certificate in the place of the certificate of the region.
    """
    found = {x["region"]: x["rewrite"].removesuffix(".mir") for x in (composition or {}).get("contexts", ())}
    require(not (found and alone(composition)), "composition mixes planned steps and contextual certificates")
    return found


def statement_name(certificate):
    """The file with the statement of a planned certificate. Both names have the digest of the statement."""
    return certificate.removesuffix(".gmir") + ".mir"


def proof_root(plan, certificates):
    return digest(dict(plan=digest(plan), certificates=sorted(certificates)))


def read(directory, name, kind):
    data = (Path(directory) / name).read_bytes()
    doc = loads(data)
    require(canonical(doc) + b"\n" == data, name + " is not canonical")
    return schema.check(doc, kind)


def write(directory, name, doc):
    schema.check(doc, doc["schema"])
    (Path(directory) / name).write_bytes(canonical(doc) + b"\n")
