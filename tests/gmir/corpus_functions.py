"""Run `gmir diff` on every combiner test that census.py handles and summarize the function rows.

Usage: corpus_functions.py LLVM_SOURCE LLC OUTPUT_DIR [--summarize-only]

For each test the first combiner RUN line gives one before/after pair, captured as census.py does.
The pair goes to OUTPUT_DIR/<test-stem>/ and the report to OUTPUT_DIR/<test-stem>/out/.
A test that already has out/report.json (or a recorded failure) is skipped, so a stopped run can resume.
OUTPUT_DIR/summary.json is written from whatever reports exist.
"""
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import census  # noqa: E402
from census import Invalid, Unsupported, CaptureLimit, capture, combiner_run, options  # noqa: E402

GMIR = census.ROOT / ".lake/build/bin/gmir"
TIMEOUT = 1800


def rows(doc, key=None):
    """Every function row of a report, with the key it has in its parent."""
    if isinstance(doc, dict):
        if "regions" in doc and "function" in doc:
            yield key, doc
        for k, value in doc.items():
            yield from rows(value, k)
    elif isinstance(doc, list):
        for value in doc:
            yield from rows(value, key)


def tests(root):
    """(stem, path, RUN line) for every test with a combiner RUN line; stems are made unique."""
    found = []
    for path in sorted((root / "llvm/test/CodeGen/AMDGPU").rglob("*.mir")):
        line = combiner_run(path.read_text())
        if line is not None:
            found.append((path, line))
    stems = Counter(p.stem for p, _ in found)
    return [(p.stem if stems[p.stem] == 1 else p.parent.name + "__" + p.stem, p, line) for p, line in found]


def one(llc, root, out, stem, path, line):
    """Capture one test and run gmir diff on it. Return a short status dict."""
    d = out / stem
    report, failed = d / "out/report.json", d / "failed.json"
    if report.exists():
        return dict(test=stem, state="done")
    if failed.exists():
        return json.loads(failed.read_text())
    d.mkdir(parents=True, exist_ok=True)
    result = dict(test=stem, file=str(path.relative_to(root)), run=line)
    try:
        work = d / "capture"
        work.mkdir(exist_ok=True)
        texts, _ = capture(llc, path, options(line, True), work)
    except (Invalid, Unsupported, CaptureLimit, ValueError, StopIteration) as exc:
        result.update(state="capture failed", reason=str(exc)[:300])
        failed.write_text(json.dumps(result, indent=1) + "\n")
        return result
    (d / "before.mir").write_text(texts["before"])
    (d / "after.mir").write_text(texts["after"])
    start = time.time()
    try:
        run = subprocess.run([str(GMIR), "diff", str(d / "before.mir"), str(d / "after.mir"), "--forward",
                              "--output", str(d / "out")], capture_output=True, text=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        result.update(state="timeout", reason="gmir diff took more than %d s" % TIMEOUT)
        failed.write_text(json.dumps(result, indent=1) + "\n")
        return result
    (d / "gmir.stdout").write_text(run.stdout)
    (d / "gmir.stderr").write_text(run.stderr)
    seconds = round(time.time() - start, 1)
    if not report.exists():
        # The command failed before it wrote a report: keep stderr as the reason.
        result.update(state="gmir failed", returncode=run.returncode, seconds=seconds, reason=run.stderr[-600:])
        failed.write_text(json.dumps(result, indent=1) + "\n")
        return result
    (d / "meta.json").write_text(json.dumps(dict(result, returncode=run.returncode, seconds=seconds), indent=1) + "\n")
    return dict(test=stem, state="done", seconds=seconds)


def normalize(reason):
    """A reason without numbers, registers and hashes, so similar failures group."""
    s = re.sub(r"%[\w.]+|\$\w+", "%R", str(reason))
    s = re.sub(r"/tmp/\S*/", "", s)
    s = re.sub(r"\b(?=[0-9a-f]*[a-f])[0-9a-f]{12,}\b", "H", s)
    s = re.sub(r"\d+", "N", s)
    return s[:160]


def summarize(out):
    """Write OUTPUT_DIR/summary.json from every report and failure that exists."""
    status, table, refuted, failures = Counter(), [], [], []
    groups = defaultdict(lambda: dict(count=0, examples=[]))
    ran = 0
    for d in sorted(p for p in out.iterdir() if p.is_dir()):
        if (d / "failed.json").exists():
            failures.append(json.loads((d / "failed.json").read_text()))
            continue
        report = d / "out/report.json"
        if not report.exists():
            continue
        ran += 1
        for key, row in rows(json.loads(report.read_text())):
            name = str(key).rpartition(":")[2]
            status[row.get("status")] += 1
            table.append({"file": d.name, "name": name, "status": row.get("status"), "scope": row.get("scope"),
                          "coverage": row.get("coverage"), "regions": len(row.get("regions") or []),
                          "function": row.get("function"), "reason": row.get("reason")})
            fn = row.get("function")
            if isinstance(fn, dict) and fn.get("status") != "PROVED":
                g = groups[normalize(fn.get("reason"))]
                g["count"] += 1
                if len(g["examples"]) < 3:
                    g["examples"].append(dict(file=d.name, function=name, reason=fn.get("reason")))
            if row.get("status") in ("REGIONS_REFUTED", "REFUTED"):
                # REFUTED comes from the older whole-function check; keep it apart by its status.
                refuted.append(dict(file=d.name, function=name, status=row["status"], counterexamples=[
                    r["counterexample"] for r in row["regions"] if r.get("counterexample")]))
    composition = sorted(([k, v] for k, v in groups.items()), key=lambda x: -x[1]["count"])
    summary = dict(totals=dict(filesRun=ran, filesFailed=len(failures), functions=len(table)),
                   statusCounts=dict(status.most_common()),
                   compositionFailures=[dict(reason=k, **v) for k, v in composition],
                   refuted=refuted, failedFiles=failures, rows=table)
    (out / "summary.json").write_text(json.dumps(summary, indent=1) + "\n")
    print(json.dumps(dict(totals=summary["totals"], statusCounts=summary["statusCounts"],
                          compositionGroups=[(x["count"], x["reason"]) for x in summary["compositionFailures"]]),
                     indent=1))


def main(source, llc, output, *flags):
    out = Path(output)
    out.mkdir(parents=True, exist_ok=True)
    if "--summarize-only" not in flags:
        root = Path(source)
        work = tests(root)
        print("tests:", len(work), flush=True)
        with ThreadPoolExecutor(3) as pool:
            for r in pool.map(lambda t: one(llc, root, out, *t), work):
                print(json.dumps(r)[:300], flush=True)
    summarize(out)


if __name__ == "__main__":
    main(*sys.argv[1:])
