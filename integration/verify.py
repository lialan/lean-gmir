"""Verify distinct GMIR rewrites and bind evidence to each original file."""
import hashlib
import json

from gisel import output_dir, record_answer
from mir import PARTIAL, Invalid, Unsupported, partial_text, read_rewrite, require_formats
from proof import assumptions, checked_results, equivalences, prove_batch, semantic_key, unknown


def require_range(text):
    """Refuse a statement that holds only for operands in the range of LLVM. Only a function claim can show the range."""
    if partial_text(text):
        raise Unsupported(f"unspecified-result: a rewrite with the line {PARTIAL!r} has no proof of the operand ranges")


def require_complete(text):
    """Refuse a statement of a user that leaves something open: the range of an operand, or the format of a value."""
    require_range(text)
    require_formats(text)


def verify_batch(directory, texts, cache, *, known=None, submitted=None, equiv=False,
                 explain=False, reverse_diagnostics=False, regions=False, directories=None):
    """Prove and replay each distinct rewrite.

    Known certificates skip search only. Every result is replayed. `regions` says that the texts are statements of
    regions. Only there does a function claim show the range that the line `partial results` leaves open.
    """
    pending, keys, reused, paths = {}, [], {}, {}
    # Identical bytes in different application domains have separate jobs and certificates.
    for i, text in enumerate(texts):
        folder = directory if directories is None else directories[i]
        stem = hashlib.sha256(text.encode()).hexdigest()
        path = folder / (stem + ".mir")
        key = stem if directories is None else path
        keys.append(key)
        if key in cache:
            continue
        paths[key] = path
        path.write_bytes(text.encode())
        lookup = text if directories is None else (folder, text)
        if known and lookup in known:
            reused[key] = known[lookup]
        item = cache[key] = dict(rewrite=path.name)
        try:
            if not regions:
                require_complete(text)
            names, dag, layout = read_rewrite(text)
            pending[key] = (text, names, dag, layout)
            item["semanticKey"] = semantic_key(dag, layout, "equivalence" if equiv else "rewrite_refinement")
        except (Invalid, Unsupported) as exc:
            item.update(status="UNSUPPORTED" if isinstance(exc, Unsupported) else "INVALID_INPUT",
                        reason=str(exc))

            if explain:
                item["explain"] = [dict(stage="decode", candidate="encoding", outcome="unavailable",
                                        reason=str(exc))]

    group = list(pending)
    if equiv or reverse_diagnostics:
        jobs = [(pending[k], paths[k], paths[k].with_suffix(".gmir")) for k in group]
        for key, answer in zip(group, equivalences(jobs, explain=explain), strict=True):
            if "certificate" in answer:
                answer["certificate"] = paths[key].with_suffix(".gmir").name
            cache[key].update(answer)
        return [cache[key] for key in keys]
    fresh = [pending[key] for key in group if key not in reused]
    if submitted is not None:
        submitted.update(row[0] for row in fresh)
    traces = {k: [] for k in group if k not in reused}
    proofs = prove_batch(fresh, list(traces.values()))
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
            jobs.append((package, paths[key], paths[key].with_suffix(".gmir")))
    if jobs:
        for (_, path, cert), answer in zip(jobs, checked_results(jobs, fresh=not reused), strict=True):
            record_answer(cache[path.stem if directories is None else path], answer, path.stem, cert)

    return [cache[key] for key in keys]


def run_verification(args):
    from regions import Batch
    from verdict import summary
    directory = output_dir(args)
    batch = Batch(directory, args.command, equiv=args.equiv, explain=args.explain)
    results = []
    for path in args.files:
        row = dict(file=str(path))
        results.append(row)
        batch.local(path.read_bytes().decode(), path.name, str(path), row.update)
    batch.finish()
    totals = summary(results, "supplied rewrites")
    report = dict(status=totals["verdict"], results=results, summary=totals)
    (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return dict(output=str(directory), **report)
