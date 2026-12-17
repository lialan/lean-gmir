"""Verify distinct GMIR rewrites and bind evidence to each original file."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
from itertools import batched
import json

from gisel import output_dir, record_answer
from mir import Invalid, Unsupported, read_rewrite
from proof import assumptions, checked_results, prove_many


def verify_batch(directory, texts, cache):
    pending, keys = {}, []
    for text in texts:
        key = hashlib.sha256(text.encode()).hexdigest()
        keys.append(key)
        if key in cache:
            continue
        path = directory/(key+".mir")
        path.write_bytes(text.encode())
        item = cache[key] = dict(rewrite=path.name)
        try:
            pending[key] = (text, *read_rewrite(text))
        except (Invalid, Unsupported) as exc:
            item.update(status="UNSUPPORTED" if isinstance(exc, Unsupported) else "INVALID_INPUT",
                        reason=str(exc))

    def check_group(group):
        proofs = prove_many([pending[key] for key in group])
        jobs = []
        for key, (_, package) in zip(group, proofs, strict=True):
            if package is None:
                _, names, dag, _ = pending[key]
                cache[key].update(status="UNKNOWN", **assumptions(names, dag))
            else:
                jobs.append((package, directory/(key+".mir"), directory/(key+".gmir")))
        if jobs:
            for (_, path, cert), answer in zip(jobs, checked_results(jobs), strict=True):
                record_answer(cache[path.stem], answer, path.stem, cert)

    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(check_group, batched(pending, 12)))
    return [cache[key] for key in keys]


def verify_files(paths, directory):
    answers = verify_batch(directory, (p.read_bytes().decode() for p in paths), {})
    results = [dict(file=str(p), **item) for p, item in zip(paths, answers, strict=True)]
    states = {item["status"] for item in results}
    status = next(s for s in ("INVALID_INPUT", "UNSUPPORTED", "REFUTED", "UNKNOWN", "PROVED")
                  if s in states)
    return dict(status=status, results=results)


def run_verification(args):
    directory = output_dir(args)
    report = verify_files(args.files, directory)
    (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return dict(output=str(directory), **report)
