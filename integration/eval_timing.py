"""Optional comparison of compiled GMIR evaluation, IPC and consumer evaluators."""
import argparse
import hashlib
import json
from math import ceil
import random
import subprocess
import sys
import time

from catalog import TOOL, bits
from replay import OUT, sample
from worker import HEADER, ROOT, call, canonical, digest, identity, load, require

sys.path.insert(0, str(TOOL))


def prepare(op, widths, count, rng):
    import numpy as np
    from girs import ir, kernels

    ws = list(widths)
    args = [["in", i, w] for i,w in enumerate(ws)]
    dag = dict(inputs=ws, nodes=[[op,[32],args]], guard=["true"],
               outputs=[[["n",0,0],args[-1]]])
    rows = [[None if rng.randrange(8) == 0 else rng.getrandbits(w) for w in ws]
            for _ in range(count)]
    job = dict(dag=dag, samples=[[sample(w,v) if v is not None else
               ["poison",bits(w,0),bits(w,0)] for w,v in zip(ws,row,strict=True)] for row in rows])
    cols = [np.array([v or 0 for v in col],np.uint64) for col in zip(*rows)]
    oks = [np.array([v is not None for v in col]) for col in zip(*rows)]

    def encode(v):
        return "poison" if v is None else bits(32,int(v))

    def scalar():
        start = time.perf_counter_ns()
        values = [ir.apply_op(op,32,ws,row) for row in rows]
        return time.perf_counter_ns()-start, list(map(encode,values))

    def vectorized():
        start = time.perf_counter_ns()
        values, valid = kernels.apply(op,32,ws,cols,oks)
        return time.perf_counter_ns()-start, [encode(v if ok else None)
                                              for v,ok in zip(values,valid,strict=True)]

    def direct():
        raw = subprocess.check_output([OUT/"eval"],input=canonical(job)+b"\n",timeout=15)
        return json.loads(raw)

    def ipc():
        start = time.perf_counter_ns()
        reply, = call("evalBatch",[job])
        return time.perf_counter_ns()-start, [r["outputs"][0][0] for r in reply["rows"]]

    return job, dict(scalar=scalar,numpy=vectorized,direct=direct,ipc=ipc)


def measure(op, job, arms, rng, repetitions, saved=None):
    count = len(job["samples"])
    pairs = []
    if saved is not None:
        require(len(saved["pairs"]) == repetitions, "incomplete evaluation")
    for i in range(repetitions):
        order = rng.sample(list(arms),len(arms))
        # Reconstruct the observations independently of the recorded timings.
        if saved is None or i == 0:
            times, observations = {}, {}
            for key in order:
                times[key], observations[key] = arms[key]()
            values = observations["direct"]
            require(len(values) == count and all(o == values for o in observations.values()),
                    f"disagreement for {op} with {count} samples")
        if saved is not None:
            times = saved["pairs"][i]["nanoseconds"]
        require(times.keys() == arms.keys() and all(type(t) is int and t > 0 for t in times.values()),
                "invalid evaluation timing")
        pairs.append(dict(order=order, nanoseconds=times, outputs=digest(values)))
    require(len({p["outputs"] for p in pairs}) == 1,"unstable results")
    summary = {}
    for arm in arms:
        ns = sorted(p["nanoseconds"][arm] for p in pairs)
        summary[arm] = dict(samplesPerSecond=1e9*count*len(ns)/sum(ns),
                            **{f"p{p}Ns":ns[ceil(p*len(ns)/100)-1] for p in (50,95,99)})
    request = dict(HEADER, method="evalBatch", items=[job])
    result = dict(op=op, samples=count, job=digest(job), ipcBytes=4+len(canonical(request)),
                  pairs=pairs, summary=summary)
    require(saved is None or canonical(result) == canonical(saved), "changed evaluation")
    return result


def versions():
    import numpy as np

    files = [OUT/"eval", ROOT/"integration/EvalTiming.lean", ROOT/"integration/eval_timing.py",
             TOOL/"girs/ir.py", TOOL/"girs/kernels.py"]
    hashes = {}
    for path in files:
        with path.open("rb") as f:
            hashes[str(path.relative_to(ROOT))] = hashlib.file_digest(f,"sha256").hexdigest()
    return dict(checker=identity(), files=hashes, numpy=np.__version__, python=sys.version)


def run(recheck):
    path = OUT/"eval-timing.json"
    if not recheck:
        path.unlink(missing_ok=True)
    saved = load(path) if recheck else None
    initial = versions()
    policy = load(ROOT/"integration/policy.json")["comparison"]
    seed = policy["seeds"][0]
    rng = random.Random(seed)
    results = []
    for op, ws in [("G_ABS",[32]),("G_XOR",[32,32]),("G_SELECT",[1,32,32])]:
        for count in (1,32,256):
            job, arms = prepare(op,ws,count,rng)
            prior = saved["results"][len(results)] if recheck else None
            results.append(measure(op, job, arms, rng, policy["minimumPairs"], prior))
    require(versions() == initial, "changed evaluation tools")
    report = dict(seed=seed, **initial, results=results,
                  scope="source evaluation only, IPC includes full request and startup")
    if recheck:
        require(canonical(saved) == canonical(report), "stale evaluation report")
    else:
        path.write_bytes(canonical(report))
    print(len(results),"evaluation configurations agree across all four paths")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    run(parser.parse_args().check)
