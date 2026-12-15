"""Optional differential timing for the nine pilot queries, outside the release path."""
from math import ceil
import random
import statistics
import sys
import time

from catalog import JOINT, TOOL, XOR, obligations, pinned
from worker import ROOT, canonical, checked_registry, exchange, identity, load, require


def legacy():
    from girs import joint, known, smt, synth
    xor, = [r for r in pinned(TOOL/"rules.json")["rules"] if r["id"] == XOR]
    pair, = [r for r in pinned(TOOL/"joint/rules.json")["rules"] if r["id"] == JOINT]
    cand = joint.candidate_from_json(pair)
    guards = {key:(dnf,strong) for role,_,key,dnf,strong in known.obligations(xor)
              if role == "dnf"}
    backend = smt.Z3Backend(timeout_ms=10000)

    def verify(rows):
        for name, widths, role, _ in rows:
            if name == JOINT:
                status, proofs, _ = joint.prove(cand,joint.Limits(),backend,[dict(widths)])
            else:
                key = tuple(map(tuple,widths))
                dnf, strong = guards[key]
                (src,tgt,ws,m), = synth.rule_schedules(xor,[key])
                if role == "commuted":
                    op,w,x,y = src
                    src = (op,w,y,x)
                status, proofs = synth.verify([(src,tgt,ws,m)],dnf,backend,(),strong)
            require(status == "valid" and len(proofs) == 1 and
                    canonical(proofs[0]["width_map"]) == canonical(widths), "legacy disagreement")
    return verify


def lean(rows, batch, registry):
    jobs = [dict(dag=d,samples=[]) for _,_,_,d in rows]
    chunks = [jobs[i:i+batch] for i in range(0,len(jobs),batch)]
    start = time.perf_counter()
    replies = exchange([("verifyBatch",c) for c in chunks])
    elapsed = time.perf_counter() - start
    replay = []
    for chunk, certs in zip(chunks,replies,strict=True):
        items = []
        for job, c in zip(chunk,certs,strict=True):
            dag = canonical(job["dag"])
            require(c["status"] == "proved" and canonical(c["dag"]) == dag and
                    c["lemma"] == registry[dag], "registry disagreement")
            items.append(dict(job,certificate=c))
        replay.append(("replay",items))
    start = time.perf_counter()
    checked = exchange(replay)
    replay_time = time.perf_counter() - start
    expected = [[dict(status="replay_accepted",checked=c) for c in group] for group in replies]
    require(canonical(checked) == canonical(expected), "replay disagreement")
    return dict(seconds=elapsed,replaySeconds=replay_time,certificateBytes=len(canonical(replies)))


def interval(values, confidence, seed):
    rng = random.Random(seed)
    draws = sorted(statistics.mean(rng.choices(values,k=len(values))) for _ in range(5000))
    tail = round((1-confidence)*len(draws)/2)
    return [draws[tail],draws[-tail-1]]


def run():
    sys.path.insert(0, str(TOOL))
    from girs import oracle as z3
    version = z3.get_full_version()
    path = ROOT/".build/paired.json"
    path.unlink(missing_ok=True)
    policy = load(ROOT/"integration/policy.json")["comparison"]
    seed = policy["seeds"][0]
    rng = random.Random(seed)
    verify = legacy()
    t = time.perf_counter()
    registry = checked_registry()
    kernel = time.perf_counter()-t
    families = {}
    for name, count in [(XOR,8),(JOINT,1)]:
        rows = [r for r in obligations() if r[0] == name]
        require(len(rows) == count, "pilot domain")
        arms = ["z3","batch"] + (["single"] if count > 1 else [])
        pairs = []
        for _ in range(policy["minimumPairs"]):
            order = rng.sample(arms,len(arms))
            runs = {}
            for arm in order:
                if arm == "z3":
                    start = time.perf_counter()
                    verify(rows)
                    runs[arm] = dict(seconds=time.perf_counter()-start)
                else:
                    runs[arm] = lean(rows,1 if arm == "single" else count,registry)
            pairs.append(dict(order=order,runs=runs))
        summary = {}
        for arm in arms:
            times = [p["runs"][arm]["seconds"] for p in pairs]
            deltas = [t-p["runs"]["z3"]["seconds"] for p,t in zip(pairs,times,strict=True)]
            summary[arm] = dict(queriesPerSecond=count/statistics.mean(times),
                                p95Seconds=sorted(times)[ceil(.95*len(times))-1],
                                pairedSecondsCI=interval(deltas,policy["confidence"],seed))
        families[name] = dict(rows=rows,pairs=pairs,summary=summary)
        print(name, summary)
    path.write_bytes(canonical(dict(checker=identity(),z3=version,seed=seed,
        scope="Fresh worker per arm, prechecked registry versus fresh solver queries. No release decision.",
        registrySeconds=kernel,confidence=policy["confidence"],families=families)))


if __name__ == "__main__":
    run()
