"""Reconstruct non-registry proofs twice in fresh, bounded Lean processes."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
import subprocess
import tempfile

from coverage_report import OUT, inventory
from worker import ROOT, canonical, checked_registry, digest, identity, load, require, unique

PROVER = ROOT / "integration/Batch.lean"
CHUNK = 64


def proof_identity():
    return dict(checker=identity(), prover=digest(PROVER.read_text()))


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


def prove_chunk(jobs, *, probe=False):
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
        raw = subprocess.check_output(["lean", *options, PROVER], cwd=ROOT, timeout=180,
                                      env=dict(os.environ, LEAN_PATH=lean_path, GMIR_JOBS=path,
                                               GMIR_PROBE="1" if probe else "0"))
    replies = [json.loads(line, object_pairs_hook=unique) for line in raw.splitlines()]
    check(jobs, replies, probe=probe)
    return replies


def prove(jobs):
    # Limit the number of declarations retained by each Lean environment.
    if len(jobs) <= CHUNK:
        return prove_chunk(jobs)
    chunks = [jobs[i:i+CHUNK] for i in range(0,len(jobs),CHUNK)]
    with ThreadPoolExecutor(max_workers=4) as pool:
        batches = pool.map(prove_chunk, chunks)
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
    proofs = prove(pending)
    if not recheck:
        require(proofs == prove(pending), "different proof replay")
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
