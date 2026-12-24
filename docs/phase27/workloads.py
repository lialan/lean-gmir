#!/usr/bin/env python3
"""Real compiler outputs of Phase 2.7, stage D, and the accounting of each function in them (27D07, 27D09, F1).

    workloads.py inputs OUT --llvm LLVM --llc LLC           run the passes of LLVM and write OUT/<set>/<file>/{before,after}.mir
    workloads.py account CORPUS RUN [--index FILE]          one JSON document with the accounting of a run of measure.py

`inputs` runs `llc` two times for each file of SETS: without the pass and with it. The two outputs are actual compiler output and no
FileCheck text. It writes OUT/<set>/index.json with each file that was requested. A file that llc rejects stays in this list with its
error, so the denominator cannot get smaller silently. OUT/<set> has the format of the historical corpus, so docs/phase26/measure.py
runs the product and strict replay on it, and docs/phase26/report.py compares two versions of the product.

`account` starts no product command. For each function it reads the two texts, the verdict in report.json and the answer of strict
replay. The scope of a function comes from its text and the inventory (tests/form_index.py) and never from its verdict:

    unchanged      the product reports NO_GMIR_CHANGE. Equal text can still contain independent choices.
    in-scope       each generic instruction has a mandatory or a preserved integer form
    out-of-scope   memory, pointers, floating point, target instructions or another deferred form
    unclassified   the text has no body on one side, or an opcode that the inventory does not have

It fails if a function has no verdict or two of them, if a claim has no function evidence that strict replay accepted, or if a number
does not agree with the total.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests"))
import form_index  # noqa: E402

AMD = ["-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx1250", "-mattr=+wavefrontsize32"]
ARM = ["-mtriple=aarch64-unknown-linux-gnu"]
# Set -> (the target options, the directory of the tests, {pass: files}). Each legalizer file has integer operations; the vector
# files have the shapes of package C. The files were selected by their operation and not by a verdict.
SETS = {
    "amdgpu-legalizer": (AMD, "AMDGPU", {"legalizer": [f"legalize-{x}" for x in (
        "abs add and anyext ashr bitreverse bswap ctls ctlz cttz ctpop extract freeze fshl icmp insert lshr merge-values mul or rotl-rotr "
        "sadde saddo saddsat sbfx select sext sext-inreg shl smax smulh smulo ssube ssubo ssubsat sub trunc uadde uaddo uaddsat ubfx "
        "umin umulh umulo unmerge-values usube usubo usubsat xor zext build-vector build-vector-trunc concat-vectors "
        "extract-vector-elt insert-vector-elt shuffle-vector").split()]}),
    "aarch64": (ARM, "AArch64", {
        "aarch64-prelegalizer-combiner": ["combine-add", "combine-ext", "combine-mul", "combine-overflow", "combine-select", "combine-trunc",
                                          "combine-shifts-undef", "combine-unmerge"],
        "legalizer": ["legalize-abs", "legalize-add", "legalize-and", "legalize-bswap", "legalize-cmp", "legalize-ext"]})}
CLAIMS = dict(PROVED="function-theorem", REFUTED="function-refutation")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def inputs(args):
    args.out.mkdir(parents=True)
    source = args.llvm / "llvm/test/CodeGen"
    with args.llc.open("rb") as f:
        tool = hashlib.file_digest(f, "sha256").hexdigest()

    def one(job):
        name, options, where, stage, file = job
        path = source / where / "GlobalISel" / f"{file}.mir"
        row = dict(file=f"llvm/test/CodeGen/{where}/GlobalISel/{file}.mir", target=where, stage=stage)
        if not path.is_file():
            return file, dict(row, captured=False, reason="the checkout does not have the file")
        row["source"] = sha(path.read_bytes())
        folder = args.out / name / file
        folder.mkdir(parents=True)
        for side, run in (("before", "none"), ("after", stage)):
            command = [str(args.llc), *options, f"-run-pass={run}", "-global-isel-abort=0", str(path), "-o", str(folder / f"{side}.mir")]
            done = subprocess.run(command, capture_output=True, text=True)
            if done.returncode:
                for left in folder.iterdir():
                    left.unlink()
                folder.rmdir()
                errors = [x for x in done.stderr.splitlines() if "error" in x.lower()] or done.stderr.splitlines()[:1] or ["no message"]
                return file, dict(row, captured=False, reason=f"llc -run-pass={run}, exit code {done.returncode}: " +
                                  re.sub(r"\S*/", "", errors[0])[:200])
            row[side] = sha((folder / f"{side}.mir").read_bytes())
        return file, dict(row, captured=True)
    for name, (options, where, stages) in SETS.items():
        (args.out / name).mkdir()
        with ThreadPoolExecutor(8) as pool:
            rows = dict(pool.map(one, [(name, options, where, stage, file) for stage, files in stages.items() for file in files]))
        doc = dict(set=name, llc=tool, options=options, files=rows)
        (args.out / name / "index.json").write_text(json.dumps(doc, indent=1) + "\n")
        print(f"{name}: {len(rows)} files requested, {sum(x['captured'] for x in rows.values())} captured")
    return 0


def replayed(run, name):
    """{function: the verdict that strict replay accepted} of one input. A row of the log names its directory, and run.json the function."""
    path, index = run / f"{name}.replay.log", run / name / "run.json"
    if not path.is_file() or not index.is_file():
        return {}
    names = {x["path"]: x["function"] for x in json.loads(index.read_text())["manifests"] if x["path"]}
    for line in reversed(path.read_text(errors="replace").splitlines()):
        if line.startswith("{"):
            answer = json.loads(line)
            if answer.get("status") != "ACCEPTED":
                return {}
            rows = {"/".join(Path(x["evidence"]).parts[-2:]): x for x in answer["manifests"]}
            return {names[at]: x["claim"]["status"] for at, x in rows.items() if x["status"] == "ACCEPTED"}
    return {}


def reason(row):
    found = row.get("reason") or (row.get("function") or {}).get("reason") or ""
    return found.partition(":")[0].strip() or "no reason"


def historical(corpus):
    """The inputs of the historical corpus. A directory without a pair is a capture that failed, and it has the reason."""
    rows = {}
    for folder in sorted(p for p in corpus.iterdir() if p.is_dir()):
        failed, meta = folder / "failed.json", folder / "meta.json"
        if failed.is_file():
            rows[folder.name] = dict(captured=False, reason=json.loads(failed.read_text())["reason"])
        else:
            found = re.search(r"-run-pass[= ]([\w,-]+)", json.loads(meta.read_text())["run"]) if meta.is_file() else None
            rows[folder.name] = dict(captured=True, target="AMDGPU", stage=found[1] if found else "not recorded")
    return rows


def account(corpus, run, index=None):
    """The accounting of one run. Raise ValueError for a number that does not agree."""
    index = index or (corpus / "index.json" if (corpus / "index.json").is_file() else None)
    listed = json.loads(index.read_text())["files"] if index else historical(corpus)
    ix, wrong = form_index.Index(), []
    count, verdicts, scoped, reasons, forms, gaps, regions, targets = (Counter() for _ in range(8))
    small, functions = {}, {}
    for name, meta in listed.items():
        if not meta["captured"]:
            continue
        old, new = (form_index.functions((corpus / name / f"{side}.mir").read_text()) for side in ("before", "after"))
        report = json.loads((run / name / "report.json").read_text())
        for side, key in (("before", "base"), ("after", "head")):
            if sha((corpus / name / f"{side}.mir").read_bytes()) != report[key]["sha256"]:
                wrong.append(f"{name}: the report is about another {side}.mir")
        rows, accepted = report["functions"], replayed(run, name)
        if lost := (old.keys() | new.keys()) ^ rows.keys():
            wrong.append(f"{name}: functions without a verdict or without a text: {sorted(lost)}")
        for f, row in rows.items():
            status, a, b = row["status"], old.get(f), new.get(f)
            count["functions"] += 1
            if status in CLAIMS and (row["basis"], row["scope"], accepted.get(f)) != (CLAIMS[status], "Function", status):
                wrong.append(f"{name}/{f}: {status} without function evidence that strict replay accepted")
            if a is None or b is None or not a.strip() or not b.strip():
                kind, why, used = "unclassified", ["no body on one side"], {}
            else:
                kind, why, used = ix.scope(a, b)
            same = status == "NO_GMIR_CHANGE"
            place = "unchanged" if same else kind
            count[place] += 1
            functions[f"{name}/{f}"] = [place, status]
            if same:
                continue
            verdicts[status] += 1
            targets[f"{meta['target']} {meta['stage']}: {status}"] += 1
            for region in row.get("regions") or ():
                regions[region["status"]] += 1
            if status not in CLAIMS:
                reasons[f"{place}: {reason(row)}"] += 1
            for x in (x.partition(":")[0] if x.startswith("DEF.") else x for x in why) if place != "in-scope" else ():
                gaps[x] += 1
            if place == "in-scope":
                scoped[status] += 1
                for form in used:
                    forms[form] += 1
                    forms[f"{form} {status}"] += 1
                if status not in CLAIMS:
                    size = len(a.splitlines()) + len(b.splitlines())
                    if reason(row) not in small or size < small[reason(row)][0]:
                        small[reason(row)] = size, f"{name}/{f}"
    changed = count["functions"] - count["unchanged"]
    parts = count["unchanged"] + count["in-scope"] + count["out-of-scope"] + count["unclassified"]
    if parts != count["functions"] or sum(verdicts.values()) != changed or sum(scoped.values()) != count["in-scope"]:
        wrong.append(f"the numbers do not agree: {count}, {verdicts}, {scoped}")
    if wrong:
        raise ValueError("\n".join(wrong))

    def rates(table, total):
        """Three separate rates. The rest has no verdict. A total of zero has no rate."""
        known = {k: table[k] for k in CLAIMS}
        known["NO FUNCTION VERDICT"] = total - sum(known.values())
        return {k: f"{100 * n / total:.1f} %" if total else "N/A" for k, n in known.items()}
    return dict(
        filesRequested=len(listed), filesCaptured=sum(x["captured"] for x in listed.values()),
        captureFailures={n: x["reason"] for n, x in listed.items() if not x["captured"]},
        functionsDiscovered=count["functions"], unchanged=count["unchanged"], changed=changed,
        changedInScope=count["in-scope"], changedOutOfScope=count["out-of-scope"], changedUnclassified=count["unclassified"],
        verdictsAllChanged=dict(sorted(verdicts.items())), verdictsInScope=dict(sorted(scoped.items())),
        unsupportedAllChanged=verdicts["UNSUPPORTED"], ratesAllChanged=rates(verdicts, changed), ratesInScope=rates(scoped, count["in-scope"]),
        regionResults=dict(sorted(regions.items())), byTargetAndPass=dict(sorted(targets.items())),
        reasons=dict(reasons.most_common()), outsideForms=dict(gaps.most_common()),
        forms={f: {k.partition(" ")[2] or "functions": n for k, n in sorted(forms.items()) if k.partition(" ")[0] == f}
               for f in sorted({k.partition(" ")[0] for k in forms})},
        smallestOpen={k: v[1] for k, v in sorted(small.items())}), functions


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    p = sub.add_parser("inputs")
    p.add_argument("out", type=Path)
    p.add_argument("--llvm", type=Path, required=True)
    p.add_argument("--llc", type=Path, required=True)
    p = sub.add_parser("account")
    p.add_argument("corpus", type=Path)
    p.add_argument("run", type=Path)
    p.add_argument("--index", type=Path)
    args = ap.parse_args()
    if args.command == "inputs":
        return inputs(args)
    try:
        doc, _ = account(args.corpus, args.run, args.index)
    except ValueError as exc:
        print(exc, file=sys.stderr)
        return 1
    print(json.dumps(doc, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
