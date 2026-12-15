"""Checkpoint proof batches and replay each in a fresh Lean process."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from functools import partial
import json
import os
import sqlite3
import subprocess
import tempfile

from coverage_report import OUT, inventory
from worker import ROOT, canonical, checked_registry, digest, identity, load, require, unique

PROVER = ROOT / "integration/Batch.lean"
CHUNK = 64


def proof_identity(prover=PROVER):
    return dict(checker=identity(), prover=digest(prover.read_text()))


def check(jobs, replies, *, probe=False):
    allowed = set(load(ROOT / "integration/policy.json")["allowedAxioms"])
    for i, (dag, reply) in enumerate(zip(jobs, replies, strict=True)):
        if probe and canonical(reply) == canonical(dict(index=i, diagnostic="inconclusive")):
            continue
        require(type(reply["index"]) is int and reply["index"] == i and
                canonical(reply["dag"]) == canonical(dag), "wrong candidate statement")
        require(type(reply["axioms"]) is list and set(reply["axioms"]) <= allowed,
                "unexpected axiom")
        require(reply["tier"] == "kernel", "wrong trust tier")


def prove_chunk(jobs, *, probe=False, prover=PROVER):
    with tempfile.TemporaryDirectory(dir=OUT) as tmp:
        path = os.path.join(tmp, "jobs.json")
        with open(path, "wb") as f:
            f.write(canonical(jobs))
        # Supervise Lean itself. Killing a timed-out Lake wrapper leaves the
        # proof process running after the temporary input has been removed.
        lean_path = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],
                                            cwd=ROOT, text=True, timeout=15).strip()
        # Reducing a closed 32-bit BITREVERSE exceeds Lean's default depth.
        options = ["-DmaxRecDepth=4096"] if all(not d["inputs"] for d in jobs) else []
        raw = subprocess.check_output(["lean", *options, prover], cwd=ROOT, timeout=180,
                                      env=dict(os.environ, LEAN_PATH=lean_path, GMIR_JOBS=path,
                                               GMIR_PROBE="1" if probe else "0"))
    replies = [json.loads(line, object_pairs_hook=unique) for line in raw.splitlines()]
    check(jobs, replies, probe=probe)
    return replies


def checkpoint(path, initial, jobs):
    # A hit saves only the first pass. Always reconstruct the proof in Lean
    # and compare every statement and axiom before using a completed chunk.
    key = digest([initial, jobs])
    with closing(sqlite3.connect(path, timeout=30)) as db:
        db.execute("CREATE TABLE IF NOT EXISTS candidate_v1 (key TEXT PRIMARY KEY, payload BLOB NOT NULL)")
        query = "SELECT payload FROM candidate_v1 WHERE key=?"
        saved = db.execute(query, (key,)).fetchone()
        replies = prove_chunk(jobs)
        payload = canonical(dict(identity=initial, jobs=jobs, replies=replies))
        if saved is None:
            require(canonical(replies) == canonical(prove_chunk(jobs)), "different proof replay")
            require(initial == proof_identity(), "checker changed during candidate replay")
            with db:
                db.execute("INSERT OR IGNORE INTO candidate_v1 VALUES (?, ?)", (key,payload))
                saved = db.execute(query, (key,)).fetchone()
        require(saved == (payload,), "changed candidate checkpoint")
    return replies


def prove(jobs, *, run_chunk=prove_chunk):
    # Limit the number of declarations retained by each Lean environment.
    if len(jobs) <= CHUNK:
        return run_chunk(jobs)
    chunks = [jobs[i:i+CHUNK] for i in range(0,len(jobs),CHUNK)]
    with ThreadPoolExecutor(max_workers=4) as pool:
        batches = pool.map(run_chunk, chunks)
        replies = [r for batch in batches for r in batch]
    # Each local index has already been checked against its own input slice.
    for i, reply in enumerate(replies):
        reply["index"] = i
    check(jobs, replies)
    return replies


def report(recheck=False):
    OUT.mkdir(exist_ok=True)
    initial = proof_identity()
    registry = checked_registry()
    pairs = [(item, dag) for item, (dag,) in
             ((r, ds) for r, ds in inventory() if r["role"] == "candidate")]
    require(len(pairs) == 318 and all(d for _, d in pairs), "candidate inventory")
    pending = [d for _, d in pairs if canonical(d) not in registry]
    if recheck:
        proofs = prove(pending)
    else:
        proofs = prove(pending, run_chunk=partial(checkpoint, OUT/"history.sqlite3", initial))
    results = iter(proofs)
    for item, dag in pairs:
        lemma = registry.get(canonical(dag))
        item["statement"] = digest(dag)
        if lemma:
            item.update(tier="registry", lemma=lemma)
        else:
            item.update(next(results))
    rows = [r for r, _ in pairs]
    counts = Counter(r["tier"] for r in rows)
    require(initial == proof_identity(), "checker changed during candidate replay")
    data = dict(**initial, counts=counts,
                scope="pure-stable-scalar-v1", candidates=rows)
    path = OUT / "candidate-proofs.json"
    if recheck:
        require(path.read_bytes() == canonical(data), "changed candidate proofs")
    else:
        path.write_bytes(canonical(data))
    print("candidate proofs", dict(counts))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    report(parser.parse_args().check)
