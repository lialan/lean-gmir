"""Check a saved directory of snapshots. No compiler, network or CHECK line.

The directory holds capture.json (`Capture/v1`) and the files that it names.
Each entry of `snapshots` gives a file and its digest, or a missing reason.
`pairing.log` names the pass log by digest, and `pairing.logFile` its path.
An optional patch.diff is the change under test, a Git patch with any path prefix. The trust of each capture
that this command writes follows from the sensitive paths of capture.json and
of patch.diff together (contract.capture_trust).
"""
import hashlib
import json

import region_capture
from gisel import finish, forward_row, functions, output_dir, region_batch, save, snapshot, subtargets
from mir import Invalid, Unsupported
from region_core import contract, schema
from target import Unknown
from worker import require


def load(directory, entry):
    """Read one named file of the directory and verify its digest."""
    path = (directory / entry["file"]).resolve()
    require(path.is_relative_to(directory.resolve()), "snapshot outside the directory")
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == entry["sha256"], "snapshot digest of " + entry["file"])
    text = data.decode()
    region_capture.check_names(text)
    return path, text


def run(args):
    source = args.directory
    capture = schema.check(json.loads((source / "capture.json").read_bytes()), "Capture/v1")
    if problem := contract.trust_problem(capture):
        raise Invalid("capture.json: " + problem)
    directory = output_dir(args)
    batch = region_batch(directory, args)
    report, cache = dict(source=capture["source"], runs=[], functions={}), {}
    diff = source / "patch.diff"
    paths = contract.sensitive([*capture["trust"].get("paths", ()),
                                *(region_capture.touched(diff.read_bytes().decode(errors="replace")) if diff.is_file() else ())])
    if paths:
        report["sensitivePaths"] = paths
    logs = capture["pairing"].get("logFiles") or {}
    for side in ("base", "patched"):
        entries = [capture["snapshots"].get(f"{side}.{k}", dict(missing="not captured")) for k in ("before", "after")]
        comparison = f"{side}.after_refines_{side}.before"
        row = dict(comparison=comparison, functions={})
        report["runs"].append(row)
        if missing := [e["missing"] for e in entries if "missing" in e]:
            failed = missing[0].startswith("compilation")
            row.update(status="COMPILATION_FAILURE" if failed else "NO_COMPARABLE_GMIR", reason=missing[0])
            continue
        try:
            one_side(batch, source, capture, side, entries, comparison, logs.get(side), row, paths)
        except (Invalid, Unsupported, Unknown) as exc:
            row.update(status="UNSUPPORTED", reason=str(exc))
    report.pop("functions")
    finish(batch, report, cache)
    names = {}
    for row in report["runs"]:
        if "status" in row:
            names[row["comparison"]] = row
        names.update({f"{row['comparison']}:{k}": v for k, v in row["functions"].items()})
    report["functions"] = names
    return save(directory, report, cache)


def one_side(batch, source, capture, side, entries, comparison, log_entry, row, paths):
    loaded = [load(source, e) for e in entries]
    texts = [t for _, t in loaded]
    a, b = (dict(snapshot(p)[1], subtargets=subtargets(t)) for p, t in loaded)
    left, right = (functions(t, "dump", forward=True) for t in texts)
    if not left or not right:
        raise Unsupported("expected LLVM YAML MIR snapshots")
    log = load(source, log_entry)[1] if log_entry else None
    pairing = capture["pairing"]
    passes = (pairing.get("pass") or "").split(",")
    hashes = [region_capture.store(batch.directory, t.encode()) for t in texts]
    trust = contract.capture_trust(paths)["capture"]
    source_kind = "paired-replay" if log is not None else "supplied"
    row["captureSource"] = source_kind
    for name in sorted(left.keys() | right.keys()):
        pair = dict(status="not-run", checks=dict(reason="no pass log"))
        if log is not None:
            pair = region_capture.pair_check(*texts, log, name, passes=passes,
                                             occurrence=pairing.get("occurrence") or 0)
        if pair["status"] == "fail" and left.get(name) and right.get(name):
            row["functions"][name] = dict(status="PAIR_UNVERIFIED", reason=pair["checks"]["reason"])
            continue
        own = region_capture.document(
            pairing=dict(pairing, function=name, log=log and region_capture.store(batch.directory, log.encode())),
            source=source_kind, argv=capture["argv"], compiler=capture["captureCompiler"],
            manager=capture["passManager"], pair=pair, paths=paths,
            snapshots={f"{side}.{k}": dict(sha256=h) for k, h in zip(("before", "after"), hashes)},
            structural=region_capture.structural_checks(*texts, name))
        forward_row(batch, name, left.get(name), right.get(name), a, b, texts, row["functions"], source=pairing["input"],
                    diff_only=False, capture=own, comparison=comparison,
                    limit=trust if trust == region_capture.UNTRUSTED else None)
    if row["functions"] and all(r and r["status"] == "PAIR_UNVERIFIED" for r in row["functions"].values()):
        row.update(status="PAIR_UNVERIFIED", reason=next(iter(row["functions"].values()))["reason"], functions={})
