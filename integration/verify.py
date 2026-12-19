"""Verify distinct GMIR rewrites and bind evidence to each original file."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
from itertools import batched
import json

from gisel import output_dir, record_answer
from mir import Invalid, Unsupported, read_rewrite
from proof import assumptions, checked_results, equivalences, prove_batch, prove_many, unknown


def verify_batch(directory, texts, cache, *, single=False, known=None, submitted=None, equiv=False, explain=False):
    """Prove and replay each distinct rewrite.

    With `single`, the whole batch shares one library check per process and a
    constant number of Lean processes. `known` maps a rewrite to a cached
    certificate. Its search is skipped and its replay is not.
    """
    pending, keys, reused = {}, [], {}
    for text in texts:
        key = hashlib.sha256(text.encode()).hexdigest()
        keys.append(key)
        if key in cache:
            continue
        path = directory/(key+".mir")
        path.write_bytes(text.encode())
        if known and text in known:
            reused[key] = known[text]
        item = cache[key] = dict(rewrite=path.name)
        try:
            pending[key] = (text, *read_rewrite(text))
        except (Invalid, Unsupported) as exc:
            item.update(status="UNSUPPORTED" if isinstance(exc, Unsupported) else "INVALID_INPUT",
                        reason=str(exc))
            if explain:
                item["explain"] = [dict(stage="decode", candidate="encoding", outcome="unavailable",
                                        reason=str(exc))]

    def check_group(group, prove=prove_many):
        if equiv:
            jobs = [(pending[key], directory/(key+".mir"), directory/(key+".gmir")) for key in group]
            for key, result in zip(group, equivalences(jobs, explain=explain), strict=True):
                if "certificate" in result:
                    result["certificate"] = key+".gmir"
                cache[key].update(result)
            return
        fresh = [pending[key] for key in group if key not in reused]
        if submitted is not None:
            submitted.update(row[0] for row in fresh)
        traces = {key: [] for key in group if key not in reused}
        proofs = prove(fresh, list(traces.values()))
        if explain:
            for key, trace in traces.items():
                cache[key]["explain"] = trace
        packages = dict(zip((key for key in group if key not in reused), (p for _, p in proofs), strict=True))
        jobs = []
        for key in group:
            package = reused.get(key) or packages[key]
            if package is None:
                _, names, dag, _ = pending[key]
                cache[key].update(unknown(traces[key]), **assumptions(names, dag))
            else:
                jobs.append((package, directory/(key+".mir"), directory/(key+".gmir")))
        if jobs:
            for (_, path, cert), answer in zip(jobs, checked_results(jobs), strict=True):
                record_answer(cache[path.stem], answer, path.stem, cert)

    if single:
        check_group(list(pending), prove_batch)
        return [cache[key] for key in keys]
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(check_group, batched(pending, 12)))
    return [cache[key] for key in keys]


def verify_files(paths, directory, *, equiv=False, explain=False):
    answers = verify_batch(directory, (p.read_bytes().decode() for p in paths), {},
                           equiv=equiv, explain=explain)
    results = [dict(file=str(p), **item) for p, item in zip(paths, answers, strict=True)]
    states = {item["status"] for item in results}
    status = next(s for s in ("INVALID_INPUT", "UNSUPPORTED", "REFUTED", "UNKNOWN", "PROVED")
                  if s in states)
    return dict(status=status, results=results)


def run_verification(args):
    directory = output_dir(args)
    report = verify_files(args.files, directory, equiv=args.equiv, explain=args.explain)
    (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return dict(output=str(directory), **report)
