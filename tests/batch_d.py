"""Phase 2.7 D. Prepare product commands, then read immutable captures and derive the handoff.

Run from the repository root. See docs/phase27/acceptance.md for the order.
All verdicts, including performance runs, go through verdicts.read with strict replay.
"""
import argparse
import json
from pathlib import Path
import statistics
import sys

import batch_results
import form_evidence
import form_index
import form_probes
import verdicts


def load(path):
    return json.loads(path.read_text())


def save(path, value):
    path.write_text(json.dumps(value, indent=1) + "\n")


def performance(folder):
    """Generate the same pairs as Phase 2.6 and an edit of one mask in the middle of the chain."""
    sys.path.insert(0, str(Path("docs/phase26").resolve()))
    import measure
    import region_fixtures as fx
    from test_regions import chain

    pairs = measure.workloads()
    pairs["edit"] = tuple(fx.module({"f": lines}) for lines in chain(512, lambda k: 7 if k == 256 else 15))
    for name, texts in pairs.items():
        for side, text in zip(("before", "after"), texts, strict=True):
            (folder / f"{name}.{side}.mir").write_text(text)
    jobs = {}
    for name in [*pairs, "incremental-cold", "incremental-warm", "incremental-edited"]:
        incremental = name.startswith("incremental-")
        if name == "edit":
            continue
        pair = ("edit" if name.endswith("edited") else "large") if incremental else name
        files = [f"{pair}.{s}.mir" for s in ("before", "after")]
        job = dict(command=["diff", *files, "--forward"])
        if incremental:
            job["env"] = dict(GMIR_CHUNK_CACHE=str(folder.parent / "chunks"), GMIR_CACHE=str(folder.parent / "proofs"))
        if name.endswith(("cold", "edited")):
            jobs[name] = job
        else:
            for k in range(3):
                jobs[f"{name}-{k}"] = job
    return jobs


def prepare(root, corpus):
    folder = (root / "in").resolve()
    folder.mkdir(parents=True)
    if corpus:
        jobs = {p.name: dict(command=["diff", str(p / "before.mir"), str(p / "after.mir"), "--forward"])
                for p in sorted(corpus.resolve().iterdir()) if (p / "before.mir").is_file() and (p / "after.mir").is_file()}
    else:
        jobs = performance(folder)
    if not jobs:
        sys.exit("no pairs")
    save(folder / "jobs.json", jobs)
    commands = verdicts.plan(jobs, folder, True)
    for row in commands.values():
        row["argv"] = ["/usr/bin/time", "-q", "-o", "{out}.usage", "-f", "%e %U %S %M", *row["argv"]]
    save(root / "commands.json", commands)


def read(folder, outputs, dest):
    """Validate the complete capture before using its reports or timing sidecars."""
    if verdicts.read(argparse.Namespace(inputs=folder, outputs=outputs, out=dest, only="", replay=True, checkout=Path.cwd())):
        raise ValueError("incomplete capture or invalid evidence")
    return load(dest / "verdicts.json")


def report(root, identity, jobs, baseline):
    folder, outputs, dest = (root / s for s in ("in", "out", "read"))
    answers = read(folder, outputs, dest)
    runs = {}
    for name, row in answers.items():
        if row["code"] or not row["answer"].get("functions"):
            sys.exit(f"{name}: no successful comparison")
        (dest / name).symlink_to((outputs / name / "out").resolve(), target_is_directory=True)
        again = f"{name}.replay"
        done = verdicts.finished(outputs / again)
        (dest / (again + ".log")).write_text(done.stdout + done.stderr)
        runs[name] = dict(code=row["code"], counts=load(dest / name / "report.json")["counts"])
        runs[again] = dict(code=done.returncode, replay=verdicts.last(done).get("status"))
        for key in (name, again):
            wall, user, system, rss = (outputs / key / "out.usage").read_text().split()
            runs[key].update(seconds=float(wall), cpu=round(float(user) + float(system), 2), peakKB=int(rss))
        if baseline:
            if runs[again]["replay"] != "ACCEPTED" or any(x["status"] != "PROVED" or x["scope"] != "Function"
                                                         for x in row["answer"]["functions"].values()):
                sys.exit(f"{name}: performance measurement without strict function proofs")
    save(dest / "runs.json", dict(checkout=identity, jobs=jobs, pairs=len(answers), runs=runs))
    if baseline:
        # Only compare a run on the very same files. Historical strict timing exists for the first repetition.
        for path in baseline.glob("*.mir"):
            if path.read_bytes() != (folder / path.name).read_bytes():
                sys.exit(f"performance input differs: {path.name}")
        previous = load(baseline / "runs.json")["runs"]
        common = {}
        for key, old in previous.items():
            name = key.removesuffix("-replay") + "-0.replay" if key.endswith("-replay") else key
            current = common[key] = runs[name]
            if any(current.get(k) != old.get(k) for k in ("code", "counts", "replay")):
                sys.exit(f"{key}: performance verdict differs from baseline")
        (root / "comparable").mkdir()
        save(root / "comparable/runs.json", dict(checkout=identity, runs=common))
        for strict in (False, True):
            groups = {}
            for name, row in runs.items():
                if name.endswith(".replay") == strict:
                    key = name.removesuffix(".replay")
                    key = key.rpartition("-")[0] if key.rpartition("-")[2].isdigit() else key
                    groups.setdefault(key, []).append(row)
            for key, group in groups.items():
                times = [r["seconds"] for r in group]
                print(key, "strict replay" if strict else "diff", len(times), "runs", times, "s, variance",
                      statistics.pvariance(times) if len(times) > 1 else "N/A", "peak KiB", max(r["peakKB"] for r in group))


def restricted(theorem):
    """Translate only the old directed proposition, preserving its program kind, polarity and operands."""
    for name in ("Refines", "RefinesInRange", "RefutedInRange"):
        for space in ("Composition", "Refutation"):
            operands = f" {space}.old {space}.new"
            ending = f".{name}" + operands
            if theorem.endswith(ending):
                return theorem.removesuffix(ending) + f".{name}On{operands} (GMIR.EntryContract.Holds {space}.inputs)"
    return theorem


def compare_batch(previous, current, *, migration=False, logs=True):
    """A solver can give a different certified model of the same failed refinement."""
    if migration and previous.get("batch") == "B":
        import batch_b
        previous = batch_b.preisel_reference(previous)
    previous, current = (dict(d, cases={n: dict(x) for n, x in d["cases"].items()}) for d in (previous, current))
    if migration and previous.get("batch") == "C":
        # Retain the original measurements. Require the newly proved vector
        # cases to have their exact entry-v2 theorem, even on a fresh replay.
        import batch_c
        required = batch_c.expectations()
        for name, old in previous["cases"].items():
            if old["expected"] in ("OPEN", "VALID") and required.get(name) == "PROVED":
                kind = "ChoiceProgram" if name.startswith("real_") else "Program"
                old.update(expected="PROVED", status="PROVED", scope="Function", reason=None,
                           theorem=f"GMIR.{kind}.Refines Composition.old Composition.new")
    for name, old in previous["cases"].items():
        new = current["cases"].get(name, {})
        # Keep both diagnostics in the records. The two budgets can expire in either order.
        if old["status"] == new.get("status") == "UNKNOWN" and {old.get("reason"), new.get("reason")} == {
                "bounded search exhausted with an open Lean goal", "Lean budget exhausted"}:
            old["reason"] = new["reason"]
        if old["status"] == new.get("status") == "REFUTED":
            for row in (old, new):
                row.pop("inputs", None)
                if "lanes" in row:
                    row["lanes"] = row["lanes"]["wrong"]
                if ".RefutedInRange " in row["theorem"] or ".RefutedInRangeOn " in row["theorem"]:
                    row["theorem"] = row["theorem"].partition(" (GMIR.entryRegs ")[0]
        if migration and old.get("theorem") and old.get("scope") == "Function":
            old["theorem"] = restricted(old["theorem"])
    return batch_results.faults(previous, current, logs)


def close(root):
    doc = load(form_index.INVENTORY)
    for b in form_evidence.BATCHES:
        record = load(root / f"batch-{b}.json")
        if wrong := compare_batch(load(Path(f"docs/phase27/batch-{b}.json")), record, migration=True):
            sys.exit("\n".join(wrong))
        if not all(x["state"] == "PASS" for x in record["ledger"].values()):
            sys.exit(f"batch {b} has an unconfirmed test or theorem")
    probes = root / "probes"
    found, wrong, compiler = form_probes.measurement(argparse.Namespace(
        inputs=probes / "in", outputs=probes / "out", out=probes / "read", verifier=probes / "verifier.json"))
    if wrong or not found:
        sys.exit(f"probe failures: {wrong}")
    changes = list(form_probes.compare(doc, found))
    for form in doc["forms"]:
        for key, row in form.get("now", {}).items():
            here = found.pop(f"{form['id']}/{key}")
            if here.keys() != row.keys():
                sys.exit(f"{key}: changed probe paths")
            for path, value in row.items():
                if value != here[path] and (path == "verifier" or value.split()[0] != here[path].split()[0]):
                    sys.exit(f"{key}: {path} changed from {value} to {here[path]}")
            row.update(here)
    if found:
        sys.exit(f"unmatched probes: {sorted(found)}")
    if compiler != doc["now"]["compiler"]:
        sys.exit(f"the probe compiler differs from the reference: {compiler}")
    delta = {}
    for form in doc["forms"]:
        before, after = form.get("measured", {}), form.get("now", {})
        if before.keys() != after.keys():
            sys.exit(f"{form['id']}: probe denominator differs from F0")
        for key in before:
            if before[key] != after[key]:
                delta[f"{form['id']}/{key}"] = dict(f0=before[key], f1=after[key])
    accounts = {name: load(root / f"{name}.json") for name in ("historical", "amdgpu-legalizer", "aarch64")}
    for name, account in accounts.items():
        previous = doc["f1"]["corpora"][name]
        for field in ("filesRequested", "filesCaptured", "functionsDiscovered"):
            if previous[field] != account[field]:
                sys.exit(f"{name}: {field} differs from the reference run")
    f1 = form_evidence.measure(doc, root, accounts, records=root)
    changes += list(form_evidence.differences(doc["f1"], f1))
    doc["f1"] = f1
    if wrong := form_evidence.faults(doc, records=root):
        sys.exit("\n".join(wrong))
    save(root / "coverage.json", doc)
    save(root / "changes.json", dict(fromF0=delta, fromReference=changes))
    (root / "atlas.jsonl").write_text("".join(json.dumps(row) + "\n" for row in form_evidence.rows(doc)))
    print(*form_evidence.trace(doc, "A01"), sep="\n")
    print(len(f1["forms"]), "forms", f1["totals"], "unmatched", f1["unmatched"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("prepare", "report", "close"))
    parser.add_argument("root", type=Path)
    parser.add_argument("--corpus", type=Path)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--identity")
    parser.add_argument("--jobs", type=int, default=16)
    args = parser.parse_args()
    if args.action == "prepare":
        prepare(args.root, args.corpus)
    elif args.action == "report":
        report(args.root, args.identity, args.jobs, args.baseline)
    else:
        close(args.root)
