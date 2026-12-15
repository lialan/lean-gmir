"""Index evidence from a completed research run. This index never admits a rule."""
import argparse
from collections import Counter
from math import isfinite
import random
from statistics import mean

from applications import BASELINE, digest as file_digest
from archive import archive
from archive_replay import BASELINE as ARCHIVE_BASELINE, run as replay_archive
from borrow import CASES as MIR, search as check_borrow, vector_search
from candidates import PROVER, check, report as check_candidates
from catalog import PIN, obligations
from clients import scan
from codegen import compare as compare_codegen
from codegen import ARMS, CASES, RESULTS, capture_trace, check as check_codegen, command, metrics, replay_output
from coverage_report import OUT, inventory, report as check_inventory
from discover import run as discover
from fact_implication import validate as validate_guards
from fold_regions import collect as collect_regions, fold_coverage
from instances import check_instances, proof_hashes
from egraph import validate as validate_graph
from materialize import validate as validate_materialization
from paired import interval
from parallel import render, schedule as parallel_schedule
from intrinsics import collect as collect_intrinsics
from opcheck import collect as collect_folds, validate as validate_folds
from roundtrips import collect as roundtrips
from synthesis import validate as check_synthesis
from worker import ROOT, canonical, checked_registry, digest, identity, load, require


def cohorts(manifests):
    # Classify the entire statement, including replacement nodes. A commuted
    # proof is required, but must not count twice toward the DNF population.
    certs = [c for m in manifests for c in m["body"]["certificates"]]
    members = []
    for (name, widths, role, dag), c in zip(obligations(), certs[:-4], strict=True):
        require(c["status"] == "proved" and canonical(c["dag"]) == canonical(dag),
                "wrong target proof")
        if role != "commuted":
            ops = {op.partition(":")[0] for op, _, _ in dag["nodes"]}
            members.append((name, role, ops))
    result = {}
    allowed = set()
    for label, additions, ordinary, joint in [
            ("logic", "AND OR XOR", (7,29), (0,0)),
            ("arithmetic", "ADD SUB MUL SEXT ZEXT TRUNC", (14,73), (8,17)),
            ("shifts", "SHL LSHR ASHR", (20,98), (15,30)),
            ("integer", "ICMP SELECT SMIN SMAX ABS", (29,137), (21,42)),
            ("conversions", "SITOFP UITOFP", (31,149), (21,42))]:
        allowed.update("G_" + op for op in additions.split())
        result[label] = {}
        for role, expected in [("dnf",ordinary), ("joint",joint)]:
            ids = [name for name, kind, ops in members if kind == role and ops <= allowed]
            require((len(set(ids)),len(ids)) == expected, f"{label} {role} coverage")
            result[label][role] = dict(ids=len(set(ids)), maps=len(ids))
    return result


def candidates(report, checker, registry):
    require(report["checker"] == checker and report["prover"] == digest(PROVER.read_text()),
            "stale candidate proofs")
    expected = [(r,ds[0]) for r,ds in inventory() if r["role"] == "candidate"]
    pending, proofs = [], []
    for (row, dag), proof in zip(expected,report["candidates"],strict=True):
        require(all(canonical(row[k]) == canonical(proof[k]) for k in row) and
                proof["statement"] == digest(dag), "wrong candidate mapping")
        if proof["tier"] == "kernel":
            pending.append(dag)
            proofs.append(proof)
        else:
            require(proof["tier"] == "registry" and registry[canonical(dag)] == proof["lemma"], "proof tier")
    check(pending,proofs)
    require(len(expected) == 318 and len(pending) == 269, "incomplete candidate proofs")
    return len(expected)


def historical_replay(overlap, replayed):
    # The independent search may add proofs but must preserve every mapping
    # already covered by the registry or the current candidate set.
    for old, new in zip(overlap, replayed, strict=True):
        expected = dict(old)
        if old["coverage"] == "unsupported" and "retainedOutput" in new:
            require(old["statement"] is None and new["statement"] is not None, "missing suffix")
            expected.update(statement=new["statement"], retainedOutput=0)
            expected["coverage"] = "unproved"
        if expected["coverage"] == "unproved" and new["coverage"] == "kernel":
            expected["coverage"] = "kernel"
        require(canonical(new) == canonical(expected), "changed historical mapping or lost proof")
    return dict(coverage=Counter(row["coverage"] for row in replayed),
                unresolved=[r for r in replayed if r["coverage"] not in ("registry","kernel")])


def measurements(samples, pairs, seed, recheck=False):
    schedule = [(case,i) for case in CASES for i in range(pairs)]
    require(Counter((s["case"],s["runs"]["off"]["pair"]) for s in samples) == Counter(schedule),
            "missing or duplicate measurement")
    rng = random.Random(seed)
    for s, (case, pair) in zip(samples, schedule, strict=True):
        require(s["case"] == case and s["order"] == rng.sample(ARMS,len(ARMS)),
                "changed measurement order")
        runs = s["runs"]
        check_codegen(case,runs)
        source = file_digest(ROOT / f"tests/codegen/{case}.ll")
        for arm, result in runs.items():
            prefix = RESULTS / f"{case}-{result['pair']}-{arm}"
            asm = prefix.with_suffix(".s")
            log = prefix.with_suffix(".log")
            expected = metrics(asm, log, case, arm)
            expected["command"] = command(ROOT / f"tests/codegen/{case}.ll", arm, asm)
            require(all(canonical(result[k]) == canonical(v) for k,v in expected.items()),
                    "changed compiler output")
            if recheck:
                replay_output(expected["command"], asm, log)
                capture_trace(expected["command"], asm, replay=True)
            require(result["arm"] == arm and type(result["pair"]) is int and result["pair"] == pair and
                    type(result["seconds"]) is float and isfinite(result["seconds"]) and
                    result["seconds"] > 0 and result["source"] == source, "measurement identity")


def parallel_runs(data, discovery, pilot, policy, checker):
    require(data["scope"] == "frozen XOR and joint windows only" and data["checker"] == checker
            and data["corpus"] == digest(discovery) and data["pilot"] == digest(pilot),
            "stale parallel search")
    groups = {k:r["evidence"]["body"]["certificates"] for k,r in discovery.items()}
    generated = digest(render(list(groups.values()), pilot["selected"]["records"]))
    expected = list(parallel_schedule(discovery, policy))
    observed = [{k:row[k] for k in ("seed","pair","workers","windows")} for row in data["samples"]]
    require(canonical(observed) == canonical(expected), "changed parallel run schedule")
    times = {}
    for row in data["samples"]:
        proofs = digest([groups[key] for key in row["windows"]])
        require(row["proofs"] == proofs and row["generated"] == generated,
                "changed parallel result")
        seconds = row["seconds"]
        require(type(seconds) is float and isfinite(seconds) and seconds > 0, "bad search time")
        times[row["seed"],row["pair"],row["workers"]] = seconds
    summary = {}
    for seed in policy["seeds"]:
        deltas = [times[seed,i,policy["workers"]] - times[seed,i,1]
                  for i in range(policy["minimumPairs"])]
        summary[str(seed)] = dict(mean=mean(deltas), interval=interval(deltas,policy["confidence"],seed))
    return dict(runs=len(expected), seconds=summary)


def probes(folds, intrinsics):
    require(canonical(intrinsics) == canonical(collect_intrinsics()), "changed intrinsic samples")
    require(canonical(folds) == canonical(collect_folds()), "changed fold samples")
    return len(intrinsics["records"])


def solver_clients(matrix, direct):
    require(canonical(matrix) == canonical(scan()), "changed client inventory")
    current = matrix["clients"]["patched"]
    require(current["direct"] == direct, "changed solver imports")
    return dict(indirect=current["indirect"], lazy=current["lazy"],
                unresolved={k:r["unresolved"] for k,r in matrix["roles"].items() if r["unresolved"]})


def guard_coverage(cases, queries):
    # The fact checker numbers unselected clauses after the selected ones.
    indices = Counter()
    expected = []
    for case in cases:
        rule = case["id"]
        for mapping, witness in zip(case["schedules"], case["witnesses"], strict=True):
            expected.append((rule, indices[rule], case["role"] == "disjuncts", mapping,
                             "vacuous" if witness is None else "proved"))
        indices[rule] += 1
    actual = [(q["rule"], q["clause"], q["selected"], q["mapping"], q["result"]["status"])
              for q in queries if "dropped" not in q]
    require(actual == expected, "inconsistent guard coverage")


def summary(recheck=False):
    if recheck:
        check_inventory(check=True)
        check_candidates(recheck=True)
        discover(resume=True)
    files = {}

    def read(name):
        path = OUT / (name + ".json")
        files[name] = file_digest(path)
        return load(path)

    guards = read("guards")
    validate_guards(guards)
    policy = load(ROOT / "integration/policy.json")
    require(policy["deployableVariants"] == [], "no qualified production variants")
    checker = identity()
    catalog = read("inventory")
    require(catalog["pin"] == PIN and catalog["scope"] == checker["header"]["profile"], "pin")
    pilot_proofs = read("certificates")
    for manifests in (pilot_proofs, catalog["manifests"]):
        require(manifests and all(m["body"]["checker"] == checker and
                digest(m["body"]) == m["sha256"] for m in manifests), "stale certificates")
    selected = cohorts(pilot_proofs)
    registry = {canonical(c["dag"]):c["lemma"] for m in catalog["manifests"]
                for c in m["body"]["certificates"] if c["status"] == "proved"}
    synthesis = read("synthesis")
    check_synthesis(canonical(synthesis), checked_registry() if recheck else registry)
    guard_coverage(synthesis["cases"], guards["queries"])
    proofs = read("candidate-proofs")
    count = candidates(proofs,checker,registry)
    historical = archive(registry, proofs["candidates"])
    path = OUT / "archive.json"
    if recheck:
        require(path.read_bytes() == canonical(historical), "changed historical classification")
    else:
        path.write_bytes(canonical(historical))
    files["archive"] = file_digest(path)
    replayed = replay_archive(recheck=recheck)
    require(replayed["checker"] == checker and replayed["prover"] == proofs["prover"],
            "stale historical proofs")
    files["archive-proofs"] = digest(replayed)
    historical_replay(load(ARCHIVE_BASELINE)["obligations"], replayed["obligations"])
    review = historical_replay(historical.pop("obligations"), replayed["obligations"])
    historical["replay"] = dict(scope=replayed["scope"], **review,
                                uniqueReconstructed=len(replayed["proofs"]))
    pilot = read("pilot")
    require(pilot["evidence"] == files["certificates"], "stale pilot")
    instances = read("mir/instances")
    code = read("codegen/measurements")
    require(code["instances"] == files["mir/instances"] == check_instances(check=True) and
            code["build"] == instances["build"] == files["pilot"] and
            instances["proofs"] == proof_hashes() and
            len(instances["instances"]) == 18, "stale observations")
    require(canonical(code["seed"]) == canonical(policy["comparison"]["seeds"][0]), "changed codegen seed")
    measurements(code["samples"],policy["comparison"]["minimumPairs"],code["seed"],recheck)
    confidence = policy["comparison"]["confidence"]
    comparison = compare_codegen(code["samples"], confidence, code["seed"])
    materialized = read("mir/add3")
    validate_materialization(materialized, recheck)
    check_borrow(MIR / "borrow.mir", read("mir/borrow"))
    vector_search(MIR / "vector-borrow.mir", read("mir/vector-borrow"))
    regions = read("mir/fold-regions")
    require(canonical(regions) == canonical(collect_regions()), "changed folded MIR regions")
    graph, folds, intrinsics = [read(k) for k in ("egraph","folds","intrinsics")]
    require(all(r["checker"] == checker for r in (graph,folds,intrinsics)) and
            graph["prover"] == digest(PROVER.read_text()), "stale checker")
    require(code["baseline"] == folds["compiler"] == intrinsics["llc"] == file_digest(BASELINE),
            "baseline mismatch")
    total, statuses, missing = validate_folds(folds["counts"])
    intrinsic_count = probes(folds, intrinsics)
    conversions = read("roundtrips")
    require(canonical(conversions) == canonical(roundtrips(checked_registry() if recheck else registry)),
            "changed conversion evidence")
    discovery = read("discovery")
    require(files["discovery"] == pilot["discovery"] and len(discovery) == 13 and
            all(r["compiler"] == code["baseline"] and r["evidence"]["body"]["checker"] == checker
            for r in discovery.values()), "stale discovery")
    runs = parallel_runs(read("parallel"), discovery, pilot, policy["comparison"], checker)
    clients = [p for p in catalog["z3Imports"]["patched"] if "/tests/" not in p]
    migration = solver_clients(read("clients"), clients)
    excluded = {"invalidLLVM":[], "unsupportedProfile":[]}
    for row in graph["foldHooks"]["excluded"]:
        key = "invalidLLVM" if row["reason"] == "different bit-field index widths" else "unsupportedProfile"
        excluded[key].append(row)
    return dict(scope="research only", deployableVariants=[], consumer=PIN, solverSurface=migration,
                checker=digest(checker), artifacts=files, registry=catalog["replayed"], targetCohorts=selected,
                guardSearch=synthesis["summary"],
                guardFeasibility=guards["feasibility"], guardRemovals=guards["removals"],
                infeasible=catalog["infeasibleGuards"], candidateProofs=count, historical=historical,
                offlineEgraphChecks=validate_graph(graph, recheck),
                byteCastEgraphChecks=list(graph["byteCasts"]["statements"]),
                integerEgraphRoundTrips=graph["integerTrips"]["rules"],
                projectedEgraphChecks=graph["projections"]["rules"],
                conditionalEgraphExtensions=graph["extensions"]["rules"],
                universalEgraphLaws=graph["laws"]["theorems"],
                refutedEgraphDirections={k:len(v["body"]["certificates"]) for k,v in graph["refuted"].items()},
                unreachableEgraphEntries=graph["laws"]["unreachable"],
                offlineMaterializations=len(materialized["proofs"]),
                foldedRegions=len(regions["proofs"]),
                foldEvents=fold_coverage(regions["regions"], graph["foldHooks"]["witnesses"]),
                foldWitnesses=graph["foldHooks"]["witnesses"],
                excludedFoldTypes=excluded,
                parallelRuns=runs["runs"], parallelVsSerial=runs["seconds"],
                instances=len(instances["instances"]), measurementGroups=len(code["samples"]),
                codegenVsOff=dict(confidence=confidence, cases=comparison),
                remainingSolverImports=clients, unsupportedEgraphEntries=graph["unsupported"],
                checkedIntrinsicSamples=intrinsic_count, checkedFoldSamples=total,
                closedFoldProofs=len(folds["proofs"]), checkedFPStatuses=statuses,
                strictFoldProofs=len(folds["strictProofs"]), nonStrictFoldProofs=len(folds["nonStrictProofs"]),
                unaryFoldProofs=len(folds["unaryProofs"]), scalarFoldProofs=len(folds["scalarProofs"]),
                integerProbeProofs=len(folds["integerProofs"]), conversionFoldProofs=folds["conversionProofs"],
                distinctNonStrictResults=len(set(folds["nonStrictProofs"])),
                unsampledOperators=missing,
                uncheckedFoldSamples=0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    path = OUT / "results.json"
    if parser.parse_args().check:
        require(path.read_bytes() == canonical(summary(recheck=True)), "results changed")
    else:
        path.unlink(missing_ok=True)
        data = summary()
        path.write_bytes(canonical(data))
        print("Research only.",len(data["remainingSolverImports"]),"consumer solver importers,",
              len(data["unsupportedEgraphEntries"]),"unclassified e-graph entries,",
              len(data["excludedFoldTypes"]["invalidLLVM"]), "invalid LLVM fold types,",
              len(data["excludedFoldTypes"]["unsupportedProfile"]), "unsupported fold types.")
