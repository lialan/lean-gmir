"""Fixed lane-wise products of stable scalar rules under a common result shuffle."""
from worker import canonical, digest, issue, replay, require


def validate(job):
    require(set(job) == {"dag","lanes","source","target","inputs"}, "vector fields")
    n, src, dst = job["lanes"], job["source"], job["target"]
    require(type(n) is int and 1 < n <= 64, "lane count")
    require(type(src) is list and 0 < len(src) <= 64 and all(
            type(i) is int and 0 <= i < n for i in src), "invalid shuffle")
    require(canonical(src) == canonical(dst), "different target shuffle")
    require(type(job["inputs"]) is list and len(job["inputs"]) * n <= 256, "batch")
    require(all(type(xs) is list and len(xs) == n for xs in job["inputs"]), "missing lane")
    return dict(dag=job["dag"], inputs=[lane for xs in job["inputs"] for lane in xs])


def evaluate(job, evaluate_row):
    scalar = validate(job)
    rows = [evaluate_row(scalar["dag"], lane) for lane in scalar["inputs"]]
    require(len(rows) == len(scalar["inputs"]), "lane coverage")
    return [[rows[i+j] for j in job["source"]] for i in range(0,len(rows),job["lanes"])]


def verify(job, registry, saved=None):
    scalar = dict(dag=validate(job)["dag"])
    key = canonical(job["dag"])
    require(key in registry, "no scalar proof")
    cert = issue([scalar]) if saved is None else saved["scalar"]
    proof, = replay([scalar],cert)
    require(proof["status"] == "proved" and proof["lemma"] == registry[key], "scalar theorem")
    bound = dict(request=job, scalar=cert, lemma="GMIR.liftLanes")
    result = dict(bound, sha256=digest(bound))
    if saved is not None:
        require(canonical(saved) == canonical(result), "stale vector evidence")
    return result
