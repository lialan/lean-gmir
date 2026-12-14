"""Resumable registry queries. A cache hit still requires independent replay."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
import json
import sqlite3

from coverage_report import OUT, inventory
from replay import examples
from catalog import obligations
from worker import ROOT, call, canonical, checked_registry, digest, identity, load, require, unique


def run(path, jobs, registry, workers):
    checker = identity()
    require(jobs and 1 <= workers <= 16, "invalid workload")
    keys = [digest([checker, "verifyBatch", job]) for job in jobs]
    distinct = {}
    for k, job in zip(keys, jobs, strict=True):
        require(canonical(distinct.setdefault(k, job)) == canonical(job), "query collision")
    with closing(sqlite3.connect(path, timeout=30)) as db:
        db.execute("CREATE TABLE IF NOT EXISTS registry_v1 (key TEXT PRIMARY KEY, payload BLOB NOT NULL)")
        certs = {}
        for k, job in distinct.items():
            row = db.execute("SELECT payload FROM registry_v1 WHERE key=?", (k,)).fetchone()
            if row:
                payload = json.loads(row[0], object_pairs_hook=unique)
                certs[k] = payload["certificate"]
                require(row[0] == canonical(dict(checker=checker, job=job, certificate=certs[k])),
                        "stale query or checker")
        missing = [k for k in distinct if k not in certs]

        def batches(method, order, items):
            chunks = [items[i:i+64] for i in range(0,len(items),64)]
            with ThreadPoolExecutor(max_workers=workers) as pool:
                results = pool.map(lambda batch: call(method, batch), chunks)
                return dict(zip(order, (r for group in results for r in group), strict=True))

        certs.update(batches("verifyBatch", missing, [distinct[k] for k in missing]))
        requests = []
        for k, job in distinct.items():
            c = certs[k]
            require(c.get("status") in ("proved","refuted") and
                    canonical(c["dag"]) == canonical(job["dag"]), "inconclusive or wrong query")
            if c["status"] == "proved":
                require(registry[canonical(job["dag"])] == c["lemma"], "wrong theorem")
            requests.append(dict(job, certificate=c))
        replies = batches("replay", distinct, requests)
        for k, reply in replies.items():
            require(canonical(reply) == canonical(dict(status="replay_accepted",checked=certs[k])),
                    "invalid cached evidence")
        require(checker == identity(), "checker changed during replay")
        with db:
            for k in missing:
                data = canonical(dict(checker=checker, job=distinct[k], certificate=certs[k]))
                db.execute("INSERT OR IGNORE INTO registry_v1 VALUES (?, ?)", (k,data))
                require(db.execute("SELECT payload FROM registry_v1 WHERE key=?",(k,)).fetchone() ==
                        (data,), "conflicting evidence")
    return [certs[k] for k in keys], dict(logical=len(jobs), verified=len(missing),
                                         replayed=len(distinct), hits=len(distinct)-len(missing))


def workload():
    rows = [(r,ds) for r,ds in inventory() if r["role"] != "candidate"]
    jobs = [dict(dag=d,samples=[]) for _,ds in rows for d in ds]
    require(len(rows) == 1192, "partial schedules")
    jobs.extend(examples(list(obligations())))
    return jobs


def catalog():
    registry = checked_registry()
    jobs = workload()
    path = OUT/"history.sqlite3"
    parallel = load(ROOT/"integration/policy.json")["comparison"]["workers"]
    results, first = run(path,jobs,registry,parallel)
    again, resumed = run(path,jobs,registry,1)
    require(results == again and resumed["verified"] == 0 and
            [c["status"] for c in results] == ["proved"]*(len(jobs)-3)+["refuted"]*3,
            "changed query results")
    print("Registry history", first, "serial resume", resumed)


if __name__ == "__main__":
    catalog()
