"""Probe historical tuples, then strictly reconstruct every successful proof."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import partial

from archive import classify, shared_statement, snapshot
from candidates import CHUNK, check, checkpoint, proof_identity, prove, prove_chunk
from catalog import joint
from coverage_report import OUT, domain, inventory
from worker import ROOT, canonical, checked_registry, load, require

BASELINE = ROOT / "results/ecfe343/archive-proofs.json"


def select(batch):
    replies = prove_chunk(batch, probe=True)
    return [d for d, r in zip(batch, replies, strict=True) if "diagnostic" not in r]


def reconstruct(batch, required, initial=None):
    # The bounded probe may time out even for a known candidate. Always
    # reconstruct those statements strictly, without loading saved verdicts.
    pending = [d for d in batch if canonical(d) not in required]
    found = set(map(canonical, select(pending))) if pending else set()
    selected = [d for d in batch if canonical(d) in required or canonical(d) in found]
    if not selected:
        return []
    if initial is not None:
        # Each selection fits one chunk. Never checkpoint a probe verdict.
        return checkpoint(OUT/"history.sqlite3", initial, selected)
    proofs = prove(selected)
    require(proofs == prove(selected), "different historical replay")
    return proofs


def run(recheck=False):
    OUT.mkdir(exist_ok=True)
    path = OUT/"archive-proofs.json"
    if not recheck:
        path.unlink(missing_ok=True)
    initial = proof_identity()
    registry = checked_registry()
    rules, paths = snapshot()
    jobs = {}
    for r in rules:
        for m in domain(r["plan"]["guards"]["width_maps"], r["proofs"]):
            dag = joint(r, dict(m)) or shared_statement(r, dict(m))
            if dag and canonical(dag) not in registry:
                jobs[canonical(dag)] = dag
    dags = list(jobs.values())
    chunks = [dags[i:i+CHUNK] for i in range(0,len(dags),CHUNK)]
    required = {canonical(dag) for row, dags in inventory() if row["role"] == "candidate"
                for dag in dags}
    # Published and local DAGs only select jobs from the rebuilt archive.
    # A weaker probe must not silently drop a previously proved statement.
    required.update(canonical(p["dag"]) for p in load(BASELINE)["proofs"])
    if recheck:
        required.update(canonical(p["dag"]) for p in load(path)["proofs"])
    replay = partial(reconstruct, required=required, initial=None if recheck else initial)
    with ThreadPoolExecutor(max_workers=8) as pool:
        proofs = [p for group in pool.map(replay, chunks) for p in group]
    for i, p in enumerate(proofs):
        p["index"] = i
    check([jobs[canonical(p["dag"])] for p in proofs], proofs)
    statements = dict.fromkeys(registry, "registry")
    for proof in proofs:
        statements[canonical(proof["dag"])] = "kernel"
    rows = list(classify(rules, paths, statements, shared=True))
    counts = Counter(r["coverage"] for r in rows)
    require(len(rows) == 2366 and sum(r["present"] for r in rows) == 30, "historical maps")
    require(initial == proof_identity(), "checker changed during archive replay")
    report = dict(scope="historical scalar statements only", **initial,
                  counts=counts, proofs=proofs, obligations=rows)
    if recheck:
        require(path.read_bytes() == canonical(report), "changed historical evidence")
    else:
        path.write_bytes(canonical(report))
    print(len(proofs), "unique reconstructed proofs,", dict(counts))
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    run(parser.parse_args().check)
