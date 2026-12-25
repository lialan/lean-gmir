"""Phase 2.11 G. Paired historical comparisons in the ordinary CI matrix."""
from collections import Counter
import json
import os
from pathlib import Path
import tempfile
import unittest

import region_fixtures as fx
import profile_baseline
import test_profile_acceptance as history
import verdicts
from docs.phase28 import workloads
from slots import limit

DOCS = fx.ROOT / "docs/phase211"
BUILD = fx.ROOT / ".build/phase24"
DIRECTION = "new_refines_old"
RESULTS = ("PROVED", "REFUTED", "UNKNOWN", "UNSUPPORTED", "INVALID_INPUT")
BASES = ("phaseStart", "before")
STAGES = ("parse_ms", "graph_ms", "prove_ms", "compose_ms", "lean_elab_ms", "library_check_ms", "cache_ms")
load, save = history.load, history.save


def capture(checkout, source, jobs, dest, cache):
    """One cold cache per input and product. Only its warm repeat can read it."""
    dest.mkdir(parents=True)
    commands = verdicts.plan(jobs, source, True)
    env = dict(os.environ, GMIR_COMPOSERS="1")
    for key in ("GMIR_CACHE", "GMIR_CHUNK_CACHE"):
        env.pop(key, None)
    for name, cmd in commands.items():
        prefix = ["/usr/bin/time", "-q", "-f", "%e %M", "-o", str(dest / (name + ".cost"))]
        if "after" not in cmd:
            prefix.extend(["env", f"GMIR_CACHE={cache / name / 'proofs'}", f"GMIR_CHUNK_CACHE={cache / name / 'chunks'}"])
        cmd["argv"] = prefix + cmd["argv"]
    verdicts.capture_commands(checkout, commands, dest, limit(), env)


def read(source, jobs, dest):
    """Read immutable captures. Retain failures even if a strict replay rejected a claim."""
    counts = Counter(dict.fromkeys(RESULTS, 0))
    functions, costs, errors, rejected, replays, budgets = {}, {}, {}, {}, {}, {}
    for name, job in jobs.items():
        here = dest / name
        run, replay = verdicts.finished(here), verdicts.finished(dest / (name + ".replay"))
        answer = verdicts.answered("diff", run, here, [])
        texts = verdicts.sources(job, source)
        expected, target = (workloads.functions(text.decode())[1].keys() for text in texts)
        if not expected or expected != target:
            raise ValueError("unpaired inputs " + name)
        rows = answer.get("functions", {})
        report = verdicts.load(here / "out/report.json")
        faults = verdicts.faults("diff", here, answer, replay, texts)
        if faults:
            errors[name] = faults
        if not rows:
            error = history.rejection(name, dict(answer=answer, code=run.returncode, stderr=run.stderr))
            rejected[name] = dict(error, status=answer.get("status"))
            if report or answer.get("status") != "INVALID_INPUT" or run.returncode != 2:
                errors.setdefault(name, []).append("incomplete diff: " + error["reason"])
            rows = {key: dict(status="REJECTED", reason=error["reason"]) for key in expected}
        elif not report:
            errors.setdefault(name, []).append("function results without a report")
        checked = verdicts.last(replay)
        reason = checked.get("reason", replay.stderr)
        if name in rejected:
            # Input validation can fail before an evidence directory exists.
            if replay.returncode != 1 or checked.get("diagnostic") != "REPLAY_REJECTED" or reason != "missing run.json":
                replays[name] = reason or "unexpected replay of a rejected input"
        elif replay.returncode or checked.get("status") != "ACCEPTED":
            # verdicts.faults validates the exact no-evidence diagnostic and excludes any claim.
            if faults or not replay.returncode:
                replays[name] = reason or "incomplete replay"
        if rows.keys() != expected or run.returncode not in (0, 2) or (run.returncode and report):
            errors.setdefault(name, []).append("function set or exit code mismatch")
        functions[name] = {}
        for key, row in rows.items():
            status = row["status"]
            claim = row.get("function") or {}
            if (status != "REJECTED" and row.get("direction") != DIRECTION or
                    status in workloads.CLAIMS and (row.get("scope") != "Function" or
                    claim.get("status") != status or not claim.get("theorem")) or status == "TOOL_ERROR"):
                errors.setdefault(name, []).append("invalid direction or verdict for " + key)
            counts[status] += 1
            functions[name][key] = dict(status=status, direction=row.get("direction"), scope=row.get("scope"),
                                        theorem=claim.get("theorem"), contract=row.get("contractHash"),
                                        reason=row.get("reason") or claim.get("reason"),
                                        extensions=row.get("semanticExtensions", []))
        cache = report["cache"] if report else dict(hits=0, misses=0)
        cost = dict(hits=cache["hits"], misses=cache["misses"])
        clock = {}
        if report:
            budgets[name] = {p.parent.name: load(p)["budget"] for p in (here / "out/evidence").glob("*/manifest.json")}
            line, = (here / "out/timing.jsonl").read_text().splitlines()
            clock = json.loads(line)
        cost.update({key: clock.get(key) or 0 for key in STAGES})
        for field, command in (("verify", name), ("replay", name + ".replay")):
            wall, peak = (dest / (command + ".cost")).read_text().split()
            cost[field + "Ms"] = round(float(wall) * 1000)
            cost[field + "PeakKiB"] = int(peak)
        costs[name] = cost
    totals = {k: (max if "Peak" in k else sum)(c[k] for c in costs.values()) for k in next(iter(costs.values()))}
    requests = totals["hits"] + totals["misses"]
    return dict(counts=dict(counts), functions=functions, jobs=costs, budgets=budgets, **totals,
                rejectedInputs=dict(Counter(r["status"] for r in rejected.values())),
                cacheHitRate=totals["hits"] / requests if requests else None,
                replayFailures=len(replays), replayErrors=replays, errors=errors, rejected=rejected)


def compare(old, new, explanations):
    """Preserve each direction and require a reviewed explanation for every claim transition."""
    issues, changes = [], []
    if old["functions"].keys() != new["functions"].keys():
        raise ValueError("job set changed")
    for job, left in old["functions"].items():
        right = new["functions"][job]
        if job in old["budgets"] and job in new["budgets"] and old["budgets"][job] != new["budgets"][job]:
            issues.append("solver budget or manifest set changed in " + job)
        if left.keys() != right.keys():
            issues.append("function set changed in " + job)
        for name in sorted(left.keys() & right.keys()):
            a, b = left[name], right[name]
            was, now = a["status"], b["status"]
            if was == now:
                continue
            key = f"{job}/{name}/{DIRECTION}/{was}/{now}"
            row = dict(key=key, before=a, after=b)
            changes.append(row)
            if was in workloads.CLAIMS or now in workloads.CLAIMS:
                note = explanations.get(key, {})
                row["review"] = note
                if (was in workloads.CLAIMS and now in workloads.CLAIMS or not note.get("reason", "").strip()
                        or not note.get("regression", "").startswith("test_")):
                    issues.append("unreviewed or contradictory claim " + key)
    issues.extend("new rejection " + k for k in new["rejected"].keys() - old["rejected"].keys())
    cost = {}
    for field in ("verifyMs", "replayMs", "verifyPeakKiB", "replayPeakKiB"):
        delta = new[field] - old[field]
        cost[field] = dict(delta=delta, growth=delta / old[field] if old[field] else None)
        if delta > .05 * old[field]:
            cost[field]["largestIncreases"] = sorted(
                ((row[field] - old["jobs"][job][field], job) for job, row in new["jobs"].items()), reverse=True)[:5]
    return dict(changes=changes, cost=cost, stagesMs={k: new[k] - old[k] for k in STAGES}, issues=issues)


def markdown(suite, summaries, comparisons):
    columns = (*RESULTS, "replayFailures", "verifyMs", "replayMs", "verifyPeakKiB", "replayPeakKiB", "cacheHitRate")
    lines = [f"### Phase 2.11 {suite}", "", "| Product | " + " | ".join(columns) + " |",
             "| --- " * (len(columns) + 1) + "|"]
    for name, data in summaries.items():
        fields = data | data["counts"]
        lines.append(f"| {name} | " + " | ".join(str(fields[k]) for k in columns) + " |")
    for name, diff in comparisons.items():
        lines.extend(["", f"#### {name} to after", ""])
        lines.append(f"{len(diff['changes'])} verdict changes. {len(diff['issues'])} issues.")
        for change in diff["changes"]:
            if "review" in change:
                note = change["review"]
                lines.append(f"- `{change['key']}` {note.get('reason', 'Review required')} {note.get('regression', '')}")
        for field, cost in diff["cost"].items():
            if "largestIncreases" in cost:
                lines.append(f"- Investigate {field} (+{cost['delta']}). Largest increases {cost['largestIncreases']}")
        lines.append(f"- Timing deltas in ms `{diff['stagesMs']}`")
    return "\n".join(lines) + "\n"


def run_history(suite, prepare):
    root = BUILD / "ci" / suite
    source = root / "inputs"
    source.mkdir(parents=True)
    jobs = prepare(source)
    save(source / "jobs.json", jobs)
    pins = load(DOCS / "baseline.json")
    if pins["corpus"] != workloads.sha((history.FIXTURES / "corpus5.tar.xz").read_bytes()):
        raise ValueError("changed historical archive")
    save(root / "environment.json", dict(pins, llvm=history.PIN, llc=workloads.sha(Path(fx.LLC).read_bytes()),
                                         toolchain=(fx.ROOT / "lean-toolchain").read_text().strip(), jobs=limit(),
                                         current=os.environ.get("GITHUB_SHA"), run=os.environ.get("GITHUB_RUN_NUMBER"),
                                         attempt=os.environ.get("GITHUB_RUN_ATTEMPT")))
    products = {name: BUILD / name for name in BASES}
    for name, checkout in products.items():
        profile_baseline.baseline(checkout, pins[name])
        if load(checkout / "identity.json") != pins[name]:
            raise ValueError("different baseline " + name)
    products["after"] = fx.ROOT
    with tempfile.TemporaryDirectory() as tmp:
        for mode in ("cold", "warm"):
            for tag, checkout in products.items():
                capture(checkout, source, jobs, root / tag / mode / "out", Path(tmp) / tag)

    problems, summaries, comparisons = [], {}, {}
    notes = load(DOCS / "changes.json")
    for mode in ("cold", "warm"):
        reports = {}
        for tag in products:
            folder = root / tag / mode
            result = reports[tag] = read(source, jobs, folder / "out")
            save(folder / "results.json", result)
            summaries[tag + "-" + mode] = {k: v for k, v in result.items() if k not in ("functions", "jobs", "budgets")}
            if result["errors"] or result["replayFailures"]:
                problems.append(f"{tag}/{mode}: invalid evidence or strict replay failure")
            if mode == "warm":
                prior = load(root / tag / "cold/results.json")
                repeat = compare(prior, result, {})
                if repeat["changes"] or repeat["issues"]:
                    problems.append(tag + ": warm verdict changed")
        for base in BASES:
            diff = compare(reports[base], reports["after"], notes[base])
            comparisons[f"{base}-{mode}"] = diff
            save(root / f"{base}-{mode}.json", diff)
            problems.extend(diff["issues"])
    save(root / "summary.json", summaries)
    (root / "report.md").write_text(markdown(suite, summaries, comparisons))
    if problems:
        raise AssertionError(problems)
    return root, jobs


@fx.real_library_check
class Comparisons(unittest.TestCase):
    def test_rejected_input_and_unbound_claim(self):
        """Named reader controls. An invalid file has no index. A claim must have one."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for side in ("before", "after"):
                (root / (side + ".mir")).write_text("---\nname: f\n...\n")
            name = "history-reader"
            jobs = {name: dict(command=["diff", "before.mir", "after.mir", "--forward"])}
            for command, code in ((name, 2), (name + ".replay", 1)):
                folder = root / command
                folder.mkdir()
                (folder / "code").write_text(str(code))
                (folder / "stdout").touch()
                (folder / "stderr").touch()
                (root / (command + ".cost")).write_text("0.02 100\n")
            save(root / name / "stdout", dict(status="INVALID_INPUT", reason="invalid MIR"))
            error = dict(diagnostic="REPLAY_REJECTED", reason="missing run.json")
            (root / (name + ".replay") / "stderr").write_text(json.dumps(error) + "\n")
            result = read(root, jobs, root)
            self.assertEqual(result["rejectedInputs"], {"INVALID_INPUT": 1})
            self.assertEqual((result["errors"], result["replayFailures"]), ({}, 0))
            (root / name / "code").write_text("0")
            save(root / name / "stdout", dict(functions={"f": dict(status="PROVED", direction=DIRECTION)}))
            result = read(root, jobs, root)
            self.assertIn(name, result["errors"])
            self.assertEqual(result["replayFailures"], 1)

    def test_claim_changes(self):
        def result(status):
            return dict(functions={"pair": {"f": dict(status=status)}}, rejected={}, jobs={}, budgets={},
                        verifyMs=1, replayMs=1, verifyPeakKiB=1, replayPeakKiB=1, **dict.fromkeys(STAGES, 0))

        claim, other, unknown = result("REFUTED"), result("PROVED"), result("UNKNOWN")
        self.assertTrue(compare(claim, unknown, {})["issues"])
        self.assertTrue(compare(unknown, other, {})["issues"])
        key = f"pair/f/{DIRECTION}/REFUTED/UNKNOWN"
        note = dict(reason="The old entry witness omits an input.", regression="test_contract_v3.Contracts.test_endpoints")
        self.assertFalse(compare(claim, unknown, {key: note})["issues"])
        self.assertTrue(compare(claim, other, {key.replace("UNKNOWN", "PROVED"): note})["issues"])
        unknown["functions"]["pair"].clear()
        self.assertTrue(compare(claim, unknown, {})["issues"])


@fx.real_library_check
class Corpus(unittest.TestCase):
    def test_historical_pairs(self):
        root, jobs = run_history("corpus", history.corpus_inputs)
        self.assertEqual(len(jobs), 81)
        for row in load(root / "summary.json").values():
            self.assertEqual(sum(row["counts"].values()), 771)


@fx.real_library_check
class Legalizer(unittest.TestCase):
    def test_workloads(self):
        root, _ = run_history("legalizer", history.workload_inputs)
        files = load(root / "inputs/index.json")["files"]
        self.assertEqual(len(files), 17)
        self.assertEqual(sum(x["functions"] for x in files.values()), 701)
        for row in load(root / "summary.json").values():
            self.assertEqual(sum(row["counts"].values()), 701)
