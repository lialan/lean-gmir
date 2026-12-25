"""Strict replay of one evidence directory. It never searches.

An adapter rebuilds both graphs from the raw snapshots and replays the
certificates. Every rejection names the field that failed.
"""
from pathlib import Path

from . import contract as contracts
from . import evidence, instances, profiles, proofplan, schema
from .binding import BindingError, check_binding, check_function, demand, guarded, relate
from .binding.audit import check_loops
from .canon import digest, local_id, sha256
from .graph.loopdoc import loop_records, obligations
from .graph.relate import pairs_of
from .relations import duties_of, offered, port_cuts, required

KINDS = {
    "capture.json": "Capture/v1", "profile.old.json": "TargetProfile/v1", "profile.new.json": "TargetProfile/v1",
    "contract.json": "ComparisonContract/v3", "graph.old.json": "FlowGraph/v1", "graph.new.json": "FlowGraph/v1",
    "alignment.json": "AlignmentPlan/v1", "regions.json": "RegionSet/v1", "coverage.json": "Coverage/v1",
    "relations.json": "RelationSet/v1", "proof-plan.json": "ProofPlan/v1", "instances.json": "InstanceRecords/v1"}
# Present only when Lean checked the theorem about the whole function.
FUNCTION = {"composition.json": "Composition/v1", "function.json": "FunctionProof/v1",
            "refutation.json": "FunctionRefutation/v1", "memory.json": "MemoryComposition/v1"}


def load(directory):
    """Read and check every bound file. Return the documents and the manifest."""
    directory = Path(directory)
    files = {}
    manifest = evidence.read(directory, "manifest.json", "EvidenceManifest/v1")
    for name, kind in KINDS.items():
        demand((directory / name).is_file(), name, "missing file")
        files[name] = evidence.read(directory, name, kind)
    for name, kind in FUNCTION.items():
        if (directory / name).is_file():
            files[name] = evidence.read(directory, name, kind)
    return files, manifest


def check_manifest(files, manifest, certificates):
    expected = evidence.manifest(
        files, files["regions.json"]["regions"], certificates, search_deps=manifest["searchDeps"],
        checker_deps=manifest["checkerDeps"], used_budget=manifest["budget"], trust=manifest["trust"],
        identity=manifest["identity"])
    for k in expected:
        demand(expected[k] == manifest[k], "manifest." + k)
    check_trust(files["capture.json"], manifest)


def check_trust(capture, manifest):
    # The trust of a capture follows from its recorded sensitive paths. A record that says otherwise is rejected.
    demand(not contracts.trust_problem(capture), "capture.json.trust", contracts.trust_problem(capture) or "")
    # The trust note repeats the capture. Both say the same, so no reader can see one and the checks the other.
    demand(manifest["trust"]["capture"] == capture["trust"]["capture"], "manifest.trust.capture",
           "differs from capture.json")


@guarded
def prepare(directory, adapter):
    """Do every step except Lean. Return the replay jobs and the last step."""
    directory = Path(directory)
    files, manifest = load(directory)
    capture, contract = files["capture.json"], files["contract.json"]
    plan, coverage = files["alignment.json"], files["coverage.json"]
    regions, relations = files["regions.json"]["regions"], files["relations.json"]
    records = files["instances.json"]["instances"]
    demand(manifest["checkerDeps"] == adapter.checker_digest(), "manifest.checkerDeps", "checker sources changed")
    schema.check(manifest["budget"], "Budget/v2")
    demand(all(0 <= value <= evidence.LIMITS[k] for k, value in manifest["budget"]["limits"].items()),
           "manifest.budget.limits")
    certificates = {}
    for x in records:
        if x["certificate"] is not None:
            path = directory / Path(x["certificate"]).name
            demand(path.is_file(), "instances[].certificate", "missing file")
            certificates[x["certificate"]] = path.read_bytes()
            demand(sha256(certificates[x["certificate"]]) == x["certificateSha256"], "instances[].certificateSha256")
    planned = {}
    for name in evidence.planned(files.get("composition.json") or files.get("memory.json")):
        # The statement is the text that Lean compares with the changed region (`planRule`).
        paths = directory / name, directory / evidence.statement_name(name)
        demand(all(p.is_file() for p in paths), "composition.blocks[].steps[].certificate", "missing file")
        planned[name] = tuple(p.read_bytes() for p in paths)
        demand(sha256(planned[name][1]) + ".gmir" == name, "composition.blocks[].steps[].certificate",
               "names another statement")
        if "memory.json" in files:
            # The statement can have operations of the old side that no region has.
            failure = adapter.context_failure(planned[name][1].decode(errors="replace"), capture, manifest["budget"])
            demand(failure is None, "memory.blocks[].steps[].certificate", failure and failure["reason"])
    # A region that needs facts has one more statement. The function theorem names it.
    contexts = (files.get("composition.json") or {}).get("contexts", [])
    for x in contexts:
        names = [x[k] for k in ("rewrite", "certificate")]
        demand(all(Path(n).name == n and (directory / n).is_file() for n in names), "composition.contexts[]", "missing file")
        text, data = ((directory / n).read_bytes() for n in names)
        demand(sha256(text) + ".mir" == x["rewrite"], "composition.contexts[].rewrite")
        demand(sha256(data) == x["certificateSha256"], "composition.contexts[].certificateSha256")
        demand(certificates.setdefault(x["certificate"], data) == data, "composition.contexts[].certificate")
        failure = adapter.context_failure(text.decode(errors="replace"), capture, manifest["budget"])
        demand(failure is None, "composition.contexts[].rewrite", failure and failure["reason"])
    check_manifest(files, manifest, {x["certificateSha256"] for x in [*records, *contexts] if x["certificateSha256"]}
                   | {sha256(data) for data, _ in planned.values()})
    # Steps 1 and 2: parse the raw snapshots again and rebuild both graphs.
    adapter.check_capture(directory, capture, manifest["identity"])
    graphs, raw, profiles = [], [], []
    for side in ("old", "new"):
        profile, graph, describe = adapter.rebuild(directory, capture, manifest["identity"], side)
        demand(digest(profile) == manifest["profileHashes"][side], f"profile.{side}.json")
        demand(graph.digest == manifest["graphs"][side], f"graph.{side}.json")
        graphs.append(graph)
        raw.append(describe)
        profiles.append(profile)
    old, new = graphs
    # Lean decides which conclusion holds: each one has its own theorem statement.
    demand(contract["conclusion"] in (contracts.REFINES, contracts.TOTAL), "contract.conclusion")
    again = contracts.build(old, new, profiles, adapter.semantic_profile(old, new),
                            conclusion=contract["conclusion"], memory=adapter.memory(old, new, profiles),
                            placement=adapter.placement(old, new))
    # An optional part that only one of the two contracts has is a difference too.
    demand(set(again) == set(contract), "contract", "other parts: " + ", ".join(sorted(set(again) ^ set(contract))))
    for side in ("source", "target"):
        demand(again[side]["semanticExtensions"] == contract[side]["semanticExtensions"],
               "contract." + side + ".semanticExtensions", "missing semantic dependency or unexpected declaration")
    for k in again:
        demand(digest(again[k]) == digest(contract[k]), "contract." + k)
    contract = again
    demand(plan["contractHash"] == digest(contract), "alignment.contractHash")
    demand(local_id({k: v for k, v in plan.items() if k != "id"}) == plan["id"], "alignment.id")
    # Step 3: bind every instance.
    gaps = check_function(old, new, contract, plan, coverage, regions)
    table = {r["id"]: r for r in regions}
    contract_hash, plan_hash, owed = digest(contract), digest(plan), duties_of(relations)
    links = dict(contractHash=contract_hash, alignmentHash=plan_hash, coverageRef=digest(coverage),
                 profile=contract["semanticProfile"])
    for r in regions:
        body = {k: v for k, v in r.items() if k not in ("id", "coverageRef", "obligationIds")}
        demand(local_id(body) == r["id"], "regions[].id")
        for k, want in links.items():
            demand(r[k] == want, "regions[]." + k)
        demand(r["obligationIds"] == owed.get(r["id"], []), "regions[].obligationIds")
        for side, g, p in (("source", old, "old"), ("target", new, "new")):
            demand((r[side]["graph"], r[side]["profile"], r[side]["raw"]) == (
                g.digest, manifest["profileHashes"][p], g.doc["rawDigest"]), f"regions[].{side}")
    demand(relations["alignmentHash"] == plan_hash and relations["regionIds"] == [r["id"] for r in regions],
           "relations.alignmentHash")
    # Only a function theorem, replayed below, resolves a loop duty or a node of the proof plan.
    # A function with memory has one proof document for the registers and the memory together.
    proved, memory = files.get("function.json"), contracts.observes_memory(contract)
    demand(("composition.json" if memory else "memory.json") not in files, "function.json", "another kind of contract")
    composition = files.get("memory.json" if memory else "composition.json")
    demand(not (memory and composition) or composition.get("model") == digest(contract["memory"]), "memory.json.model")
    duties = obligations(loop_records(old, new, plan, pairs_of(coverage["contextBlocks"], old, new)), plan, old, new,
                         regions, contract["conclusion"], composition=composition if proved else None)
    # The evidence of a duty is a digest of the composition. It is compared after Lean checked
    # the composition, so that a changed composition is refused by Lean and not by a digest.
    def bare(rows):
        return [{k: v for k, v in row.items() if k != "evidence"} for row in rows]
    demand(bare(duties) == bare(relations["obligations"]), "relations.obligations")
    demand(all((row["evidence"] is None) == (proved is None) for row in relations["obligations"]),
           "relations.obligations")
    check_loops((old, new), regions, relations["obligations"])
    cuts = port_cuts(plan)
    for key, rows in (("requires", [x for r in regions for x in required(cuts, r)]),
                      ("offers", [x for r in regions for x in offered(r)])):
        listed = [x for site in relations["boundaries"] for x in site[key]]
        wanted = {x["id"]: x for x in rows}
        demand(all(x["boundaryId"] == site["id"] for site in relations["boundaries"] for x in site[key]) and
               sorted(x["id"] for x in listed) == sorted(x["id"] for x in rows) and all(wanted[x["id"]] == x for x in listed),
               f"relations.boundaries[].{key}")
    for site in relations["boundaries"]:
        for x in site["candidates"]:
            # Phase 1 discovery never closes a relation.
            demand(x["status"] == "unresolved", "relations.boundaries[].status")
            demand(x["source"] == "hint" or local_id({k: v for k, v in x.items() if k != "id"}) == x["id"],
                   "relations.boundaries[].candidates")
    seen, jobs = set(), {}
    relation = relate(old, new, plan, coverage)
    for x in records:
        r = table.get(x["regionId"])
        demand(r is not None and x["regionId"] not in seen, "instances[].regionId")
        seen.add(x["regionId"])
        text = check_binding(old, new, contract, relation, r, x, adapter.syntax, limits=manifest["budget"]["limits"])
        demand(x["status"] in ("PROVED", "REFUTED", "UNSUPPORTED", "INVALID_INPUT", "UNKNOWN"),
               "instances[].status")
        failure = adapter.statement_failure(x["dag"], text, capture, manifest["budget"])
        demand(x["failure"] == failure, "instances[].failure")
        if failure:
            demand(x["status"] == failure["status"] and x["certificate"] is None
                   and x["certificateSha256"] is None, "instances[].failure.status")
        certificate_sha = x["certificateSha256"]
        want = instances.record(r, x["dag"], contract, checker_deps=manifest["checkerDeps"],
                                search_deps=manifest["searchDeps"],
                                raw={s: f(r[k]["coveredIds"]) for s, f, k in zip(("old", "new"), raw,
                                                                                ("source", "target"))},
                                rewrite=None if failure else sha256(text.encode()) + ".mir",
                                failure=failure, status=x["status"],
                                certificate=x["certificate"], certificate_sha=certificate_sha)
        for k in want:
            demand(want[k] == x[k], "instances[]." + k)
        demand((x["status"] in ("PROVED", "REFUTED")) == (x["certificate"] is not None), "instances[].status")
        if x["certificate"]:
            job = certificates[x["certificate"]], text.encode()
            demand(jobs.setdefault(x["certificate"], job) == job, "instances[].certificate", "used for two statements")
            demand(not r["gaps"], "instances[].status", "a region with a gap has a certificate")
    for name, job in planned.items():
        demand(jobs.setdefault(name, job) == job, "composition.blocks[].steps[].certificate", "used for two statements")
    for r in regions:
        demand(r["id"] in seen or r["gaps"], "instances[] coverage", r["id"])
        if r["id"] not in seen and all(g["name"] == "verifier-limit" for g in r["gaps"]):
            check_binding(old, new, contract, relation, r, None, adapter.syntax, limits=manifest["budget"]["limits"])
    # Without a changed region the sides differ in dead code or order only, and Lean checks each step.
    # With steps `planned` or `float` the composition has its own rule for each change, and Lean checks that the steps
    # cover both functions. The region records are then no premise of the theorem.
    # A region without its own proof needs a contextual statement. Lean ties it to its step.
    # A row `edge-N` belongs to a fact about a PHI (`composition.joins`), and Lean ties it to its edge.
    contextual = {x["region"] for x in contexts if not x["region"].startswith("edge-")}
    complete = contextual <= seen and (evidence.alone(composition) or len(seen) == len(regions) and all(
        x["status"] == "PROVED" or x["regionId"] in contextual for x in records))
    # The proof plan names the contextual statements, so they are checked before it.
    demand(complete or not contexts, "function.json", "a region is not proved")
    if contextual:
        adapter.context_check(composition, dict(old=old.doc, new=new.doc), regions)
    proofplan.validate(files["proof-plan.json"], regions, coverage, records, relations, composition)
    again = proofplan.build(plan, contract, coverage, regions, relations, records,
                            theorem=proved["theorem"] if proved else None, composition=composition)
    demand(again == files["proof-plan.json"], "proof-plan.nodes")
    # The function-level theorem. Its files and the trust note go together.
    function = proved
    demand((function is None) == (composition is None), "function.json",
           "needs " + ("memory.json" if memory else "composition.json"))
    refutation = files.get("refutation.json")
    demand(function is None or refutation is None, "refutation.json", "a function is not proved and refuted")
    demand((manifest["trust"]["binding"] == "lean-checked") == (function is not None or refutation is not None),
           "manifest.trust.binding")
    blocked = [g["name"] for g in contracts.target_gaps(contract)]
    unmodeled = contracts.memory_gaps(contract)
    for name, claim in (("function.json", function), ("refutation.json", refutation)):
        demand(not (claim and unmodeled), name,
               "a function claim needs a model of each memory effect: " + ", ".join(unmodeled))
        demand(not (claim and blocked), name, "a function claim needs one machine and one entry state: " + ", ".join(blocked))
        demand(not (claim and contracts.capture_gaps(capture)), name,
               "a function claim needs a trusted capture: "
               + ", ".join(contracts.capture_gaps(capture)) + " (trust " + capture["trust"]["capture"] + ")")
    if refutation:
        demand(manifest["trust"]["transport"] == "kernel-chunks", "manifest.trust.transport")
        for k, v in dict(graphs=manifest["graphs"], contractHash=digest(contract),
                         conclusion=contract["conclusion"]).items():
            demand(refutation[k] == v, "refutation." + k)
        demand(("memory" in refutation) == memory, "refutation.memory")
    if function:
        demand(manifest["trust"]["transport"] == "kernel-chunks", "manifest.trust.transport")
        # A memory composition names each certificate that it uses, and Lean checks each instruction of both functions.
        demand(complete, "function.json", "a region is not proved")
        for x in contexts:
            job = certificates[x["certificate"]], (directory / x["rewrite"]).read_bytes()
            demand(jobs.setdefault(x["certificate"], job) == job, "composition.contexts[].certificate",
                   "used for two statements")
        want = dict(composition=digest(composition), graphs=manifest["graphs"], contractHash=digest(contract),
                    conclusion=contract["conclusion"])
        for k, v in want.items():
            demand(function[k] == v, "function." + k)
        demand(composition["graphs"] == manifest["graphs"] and composition["conclusion"] == contract["conclusion"],
               "composition.graphs")

    def finish(answers):
        results = dict(zip(jobs, answers, strict=True))
        for x in records:
            if x["certificate"]:
                demand(results[x["certificate"]]["status"] == x["status"], "instances[].status")
        demand(all(results[name]["status"] == "PROVED" for name in planned), "composition.blocks[].steps[].certificate",
               "is not a proof")
        for x in contexts if function else ():
            demand(results[x["certificate"]]["status"] == "PROVED", "composition.contexts[].status")
        if function:
            # Lean checks the composition again, from the rebuilt graphs and the bound certificates.
            checked = adapter.function_check(composition, dict(old=old.doc, new=new.doc), jobs, contract, capture)
            for k in ("theorem", "axioms", "lean", "programs"):
                demand(checked[k] == function[k], "function." + k)
            demand(duties == relations["obligations"], "relations.obligations")
        if refutation:
            # The kernel runs both rebuilt functions on the recorded entry state again.
            checked = adapter.recorded_refutation(dict(old=old.doc, new=new.doc), refutation, contract, manifest)
            for k in ("theorem", "axioms", "lean", "programs"):
                demand(checked[k] == refutation[k], "refutation." + k)
        return report(regions, records, jobs, gaps, results, manifest["searchDeps"] != adapter.search_digest(),
                      contract, function, refutation,
                      {a for graph in graphs for a in getattr(graph, "expansion_axioms", ())})
    return list(jobs.values()), finish


def check(directory, adapter):
    """Step 4 replays each distinct certificate once."""
    jobs, finish = prepare(directory, adapter)
    return finish(adapter.replay(jobs) if jobs else [])


def report(regions, records, jobs, gaps, results, stale, contract, function=None, refutation=None, expansion_axioms=()):
    expanded = contract["semanticExtensions"]
    proofs = [*(["certificates"] if jobs else []), *(["semanticExtensions"] if expanded else []),
              *(["library"] if jobs or function or refutation or expanded else [])]
    axioms = {a for r in results.values() for a in r["axioms"]} | set((function or refutation or {}).get("axioms", ()))
    axioms.update(expansion_axioms)
    # Each claim about memory names its execution scope and its interference assumption.
    scope = {k: v for k, v in contract.items() if k == "memory"}
    return dict(
        **profiles.summary(contract), status="ACCEPTED", function=dict(status="PROVED", theorem=function["theorem"], scope="Function",
                                         assumptions=contracts.assumptions(contract),
                                         conclusion=function["conclusion"], **scope) if function else dict(
            status="REFUTED", theorem=refutation["theorem"], scope="Function", inputs=refutation["inputs"],
            ends={s: e["kind"] for s, e in refutation["ends"].items()},
            assumptions=contracts.assumptions(contract, refutation["ends"]),
            conclusion=refutation["conclusion"], **scope) if refutation else None,
        regions=len(regions), bindingChecks=len(records), uniqueCertificates=len(jobs),
        proved=sum(x["status"] == "PROVED" for x in records), refuted=sum(x["status"] == "REFUTED" for x in records),
        gaps=gaps, searchDepsChanged=stale,
        skipped=[dict(regionId=x["regionId"], **x["failure"]) for x in records if x["failure"]],
        rechecked=["snapshots", "profiles", "graphs", "contract", "alignment", "coverage", "regions", "relations",
                   "instances", "proof-plan", *proofs, *(["composition"] if function else []),
                   *(["refutation"] if refutation else [])],
        trusted=["MIR text parser", "operation table", "Python binding check", "capture by the compiler",
                 *(["GMIR program renderer"] if function or refutation else []), "kernel and axioms " + ", ".join(sorted(axioms))])


__all__ = ["BindingError", "check", "prepare"]
