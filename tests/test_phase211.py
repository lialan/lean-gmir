"""Phase 2.11 G. Paired historical comparisons in the ordinary CI matrix."""
from collections import Counter
import json
import os
from pathlib import Path
import tempfile
import unittest

import command_time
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


def corpus_inputs(root):
    """Keep pure and memory certificates in separate output directories on all three products.

    The phase-start batch groups requests by contract but names files only
    by rewrite text. A common rewrite in two groups collides on creation.
    """
    jobs = history.corpus_inputs(root)
    mixed = {}
    for name, job in list(jobs.items()):
        sides = [workloads.functions(text.decode()) for text in verdicts.sources(job, root)]
        (_, old), (_, new) = sides
        if old.keys() != new.keys():
            raise ValueError("unpaired inputs " + name)
        memory = {n for n in old if ":: (" in old[n] or ":: (" in new[n]}
        if not memory or memory == old.keys():
            continue
        mixed[name] = job
        for part, names in ((name, old.keys() - memory), (name + "-memory", memory)):
            paths = []
            for side, (header, docs) in zip(("before", "after"), sides):
                path = root / f"{part}.{side}.mir"
                path.write_text(header + "".join(doc for n, doc in docs.items() if n in names))
                paths.append(str(path))
            jobs[part] = dict(command=["diff", *paths, "--forward"])
    save(root / "mixed.json", mixed)
    return jobs


def capture(checkout, source, jobs, dest, cache):
    """One cold cache per input and product. Only its warm repeat can read it."""
    dest.mkdir(parents=True)
    commands = verdicts.plan(jobs, source, True)
    env = dict(os.environ, GMIR_COMPOSERS="1")
    for key in ("GMIR_CACHE", "GMIR_CHUNK_CACHE"):
        env.pop(key, None)
    for name, cmd in commands.items():
        prefix = command_time.prefix(dest / (name + ".cost"), "%e %M")
        if "after" not in cmd:
            prefix.extend(["env", f"GMIR_CACHE={cache / name / 'proofs'}", f"GMIR_CHUNK_CACHE={cache / name / 'chunks'}"])
        cmd["argv"] = prefix + cmd["argv"]
    verdicts.capture_commands(checkout, commands, dest, limit(), env)


def row_errors(rows):
    """Check forward diff rows before adding placeholders for rejected files."""
    errors = []
    for key, row in rows.items():
        status = row["status"]
        claim = row.get("function") or {}
        # gisel.forward_row returns before queuing a comparison if either body
        # is unavailable, including when the Legalizer marks it failedISel.
        if ("direction" not in row and "comparison" not in row
                and status in ("UNSUPPORTED", "NO_COMPARABLE_GMIR")
                and (row.get("base") is False or row.get("head") is False)
                and not verdicts.stated(row)):
            continue
        bad_claim = status in workloads.CLAIMS and (
            row.get("scope") != "Function" or claim.get("status") != status or not claim.get("theorem"))
        if row.get("direction") != DIRECTION or status == "TOOL_ERROR" or bad_claim:
            errors.append("invalid direction or verdict for " + key)
    return errors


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
        if problems := faults + row_errors(rows):
            errors[name] = problems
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
            note = explanations.get(key, {})
            changes.append(dict(key=key, before=a, after=b, review=note))
            if not note.get("reason", "").strip():
                issues.append("unexplained verdict change " + key)
            if was in workloads.CLAIMS or now in workloads.CLAIMS:
                if (was in workloads.CLAIMS and now in workloads.CLAIMS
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


def review_costs(suite, base, cold, warm, notes):
    """Require a bounded disposition for increases seen with both cache states."""
    for field, cost in warm["cost"].items():
        prior = cold["cost"][field]
        if "largestIncreases" not in cost or "largestIncreases" not in prior:
            continue
        key = f"{suite}/{base}/{field}"
        note = notes.get(key, {})
        cost["review"] = prior["review"] = note
        if (not note.get("reason", "").strip() or not note.get("disposition", "").strip()
                or any(c["growth"] is None or c["growth"] > note.get("maxGrowth", 0) for c in (prior, cost))):
            warm["issues"].append("unreviewed sustained increase " + key)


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
            note = change["review"]
            lines.append(f"- `{change['key']}` {note.get('reason', 'Review required')} {note.get('regression', '')}")
            for side in ("before", "after"):
                if reason := change[side].get("reason"):
                    lines.append(f"  - {side} `{reason}`")
        for field, cost in diff["cost"].items():
            if "largestIncreases" in cost:
                lines.append(f"- Investigate {field} (+{cost['delta']}). Largest increases {cost['largestIncreases']}")
                if review := cost.get("review"):
                    lines.append(f"  - {review['reason']} {review['disposition']}")
        lines.extend(f"- {issue}" for issue in diff["issues"])
        lines.append(f"- Timing deltas in ms `{diff['stagesMs']}`")
    return "\n".join(lines) + "\n"


def archive_commands(source, saved):
    # verdicts resolves job paths under inputs. The standalone Legalizer
    # runner executes commands.json from the checkout instead.
    for name, field in (("jobs.json", "command"), ("mixed.json", "command"), ("commands.json", "argv")):
        path = saved / name
        if not path.is_file():
            continue
        try:
            commands = load(path)
        except json.JSONDecodeError:
            # Preserve a truncated file from an interrupted run as it was.
            continue
        changed = False
        for entry in commands.values():
            argv = entry[field]
            for i, arg in enumerate(argv):
                if arg.endswith(".mir") and Path(arg).is_relative_to(source):
                    relative = Path(arg).relative_to(source)
                    argv[i] = str(saved / relative if field == "argv" else relative)
                    changed = True
        if changed:
            path.write_text(json.dumps(commands, indent=1) + "\n")


def history_root(build, suite):
    root = build / "ci" / suite
    if root.is_dir():
        # Preserve the previous inputs and captures outside the current CI artifact.
        previous = Path(tempfile.mkdtemp(dir=build, prefix="previous-"))
        saved = root.rename(previous / suite)
        archive_commands(root / "inputs", saved / "inputs")
    (root / "inputs").mkdir(parents=True)
    return root


def run_history(suite, prepare):
    root = history_root(BUILD, suite)
    source = root / "inputs"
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
        profile_baseline.restore(checkout, pins[name])
        profile_baseline.build(checkout, pins[name])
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
            comparisons[f"{base}-{mode}"] = compare(reports[base], reports["after"], notes[base])
    for base in BASES:
        review_costs(suite, base, comparisons[base + "-cold"], comparisons[base + "-warm"], notes["performance"])
    for name, diff in comparisons.items():
        save(root / f"{name}.json", diff)
        problems.extend(diff["issues"])
    save(root / "summary.json", summaries)
    (root / "report.md").write_text(markdown(suite, summaries, comparisons))
    if problems:
        raise AssertionError(problems)
    return root, jobs


@fx.real_library_check
class Comparisons(unittest.TestCase):
    def test_history_rerun(self):
        name = "legalize-store-0"

        def prepare(root, fixture):
            source = root / "inputs"
            folder = source / "captures/legalize-store"
            folder.mkdir(parents=True)
            paths = []
            for side in ("before", "after"):
                path = folder / f"{name}.{side}.mir"
                path.write_bytes((history.FIXTURES / "memory/packing" / f"{fixture}.{side}.mir").read_bytes())
                paths.append(path)
            jobs = {name: dict(command=["diff", *map(str, paths), "--forward"])}
            save(source / "jobs.json", jobs)
            save(source / "commands.json", verdicts.plan(jobs, source, True))
            return [path.read_bytes() for path in paths]

        with tempfile.TemporaryDirectory() as tmp:
            build = Path(tmp)
            first = history_root(build, "legalizer")
            original = prepare(first, "real")
            (first / "after/cold/out").mkdir(parents=True)
            (first / "report.md").write_text("previous report")

            second = history_root(build, "legalizer")
            self.assertEqual(second, build / "ci/legalizer")
            self.assertTrue((second / "inputs").is_dir())
            self.assertEqual(list(second.rglob("*")), [second / "inputs"])
            replacement = prepare(second, "controls")
            self.assertNotEqual(original, replacement)
            saved, = build.glob("previous-*/legalizer")
            self.assertTrue((saved / "after/cold/out").is_dir())
            self.assertEqual((saved / "report.md").read_text(), "previous report")
            for root, expected in ((saved, original), (second, replacement)):
                source = root / "inputs"
                jobs = load(source / "jobs.json")
                self.assertEqual(verdicts.sources(jobs[name], source), expected)
                self.assertEqual(verdicts.plan(jobs, source, True), load(source / "commands.json"))

            source = saved / "inputs"
            jobs = load(source / "jobs.json")
            alias = build / "alias"
            (build / "results").mkdir()
            alias.symlink_to("results", target_is_directory=True)
            out = alias / "repeat"
            capture(fx.ROOT, source, jobs, out, build / "cache")
            result = read(source, jobs, out)
            self.assertEqual(result["errors"], {})
            self.assertEqual(result["replayErrors"], {})
            self.assertEqual(verdicts.last(verdicts.finished(out / (name + ".replay")))["status"], "ACCEPTED")

    def test_mixed_report(self):
        failed = dict(status="UNSUPPORTED", base=True, head=False, reason="target: unsupported stage: failedISel")
        missing = dict(status="NO_COMPARABLE_GMIR", base=False, head=True, reason="missing function or body in snapshot")
        compared = dict(status="UNKNOWN", direction=DIRECTION, comparison="base.after_refines_base.before")
        rows = dict(failed=failed, missing=missing, compared=compared)
        self.assertEqual(row_errors(rows), [])
        for status in ("PROVED", "REFUTED"):
            claim = dict(status=status, theorem="claim")
            undirected = dict(status=status, scope="Function", function=claim)
            self.assertTrue(row_errors(dict(rows, compared=undirected)))
            self.assertTrue(row_errors(dict(rows, failed=dict(failed, function=claim))))
        self.assertTrue(row_errors(dict(rows, failed=dict(failed, direction="old_refines_new"))))
        self.assertTrue(row_errors(dict(rows, compared=dict(status="UNSUPPORTED", comparison=compared["comparison"]))))
        self.assertTrue(row_errors(dict(rows, compared=dict(status="UNKNOWN"))))

    def test_public_sources(self):
        pins = load(DOCS / "baseline.json")
        for name in BASES:
            with self.subTest(product=name), tempfile.TemporaryDirectory() as tmp:
                pin = pins[name]
                product = Path(tmp) / "product"
                profile_baseline.restore(product, pin)
                for tree in ("integration", "region-core"):
                    cache = product / tree / "__pycache__"
                    cache.mkdir()
                    (cache / "worker.cpython-313.pyc").write_bytes(b"stale")
                profile_baseline.restore(product, pin)
                (product / "integration" / "extra.py").touch()
                with self.assertRaisesRegex(ValueError, ":integration expected"):
                    profile_baseline.restore(product, pin)
                # The public exports differ in a blob at phase start and also a tree at G.
                path = "integration" if name == "before" else "GMIR.lean"
                pin["product"][path] = "0" * 40
                with self.assertRaisesRegex(ValueError, f":{path} expected"):
                    profile_baseline.restore(Path(tmp) / "wrong", pin)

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
        refused = result("UNSUPPORTED")
        self.assertTrue(compare(unknown, refused, {})["issues"])
        key = f"pair/f/{DIRECTION}/UNKNOWN/UNSUPPORTED"
        reason = "The target mode has no model."
        change = compare(unknown, refused, {key: dict(reason=reason)})
        self.assertFalse(change["issues"])
        self.assertIn(reason, markdown("legalizer", {}, {"before-cold": change}))
        unknown["functions"]["pair"].clear()
        self.assertTrue(compare(claim, unknown, {})["issues"])

    def test_sustained_increase(self):
        def issues(notes):
            old = dict(functions={}, rejected={}, jobs={}, budgets={}, verifyMs=100, replayMs=100,
                       verifyPeakKiB=100, replayPeakKiB=100, **dict.fromkeys(STAGES, 0))
            cold = compare(old, dict(old, verifyMs=110), {})
            warm = compare(old, dict(old, verifyMs=106), {})
            review_costs("corpus", "before", cold, warm, notes)
            return warm["issues"]

        key = "corpus/before/verifyMs"
        note = dict(reason="Additional model checks.", disposition="Retain the checks.", maxGrowth=.10)
        self.assertTrue(issues({}))
        self.assertTrue(issues({key: dict(note, disposition="")}))
        self.assertTrue(issues({key: dict(note, maxGrowth=.09)}))
        self.assertFalse(issues({key: note}))


@fx.real_library_check
class Corpus(unittest.TestCase):
    def test_historical_pairs(self):
        root, jobs = run_history("corpus", corpus_inputs)
        self.assertEqual(len(list((root / "inputs/historical").glob("*/before.mir"))), 81)
        self.assertEqual(len(jobs), 87)  # Six mixed files each supply two disjoint partitions.
        for row in load(root / "summary.json").values():
            self.assertEqual(sum(row["counts"].values()), 771)

        # Exercise both contracts in one invocation on the current product.
        # Keep these repeats out of the historical totals and timing deltas.
        source = root / "inputs"
        mixed = load(source / "mixed.json")
        self.assertEqual(len(mixed), 6)
        runs = {}
        with tempfile.TemporaryDirectory() as tmp:
            for mode in ("cold", "warm"):
                folder = root / "after/mixed" / mode
                capture(fx.ROOT, source, mixed, folder / "out", Path(tmp))
                runs[mode] = read(source, mixed, folder / "out")
                save(folder / "results.json", runs[mode])
        for mode, result in runs.items():
            self.assertEqual(result["errors"], {}, mode)
            self.assertEqual(result["replayErrors"], {}, mode)
            self.assertEqual(result["rejected"], {}, mode)
            split = load(root / "after" / mode / "results.json")["functions"]
            for name, rows in result["functions"].items():
                parts = split[name] | split[name + "-memory"]
                self.assertEqual({k: v["status"] for k, v in rows.items()},
                                 {k: v["status"] for k, v in parts.items()}, (mode, name))
        cold, warm = runs["cold"], runs["warm"]
        self.assertGreater(cold["misses"], 0)
        self.assertGreater(warm["hits"], 0)
        # Check emitted region certificates even if the cache failed to save them.
        for name in mixed:
            output = root / "after/mixed/cold/out" / name / "out"
            if any(output.rglob("*.gmir")):
                self.assertGreater(cold["jobs"][name]["misses"], 0, name)
                self.assertGreater(warm["jobs"][name]["hits"], 0, name)
        self.assertEqual(cold["functions"], warm["functions"])
        self.assertEqual(cold["budgets"], warm["budgets"])


@fx.real_library_check
class Legalizer(unittest.TestCase):
    def test_workloads(self):
        root, _ = run_history("legalizer", history.workload_inputs)
        files = load(root / "inputs/index.json")["files"]
        self.assertEqual(len(files), 17)
        self.assertEqual(sum(x["functions"] for x in files.values()), 701)
        for row in load(root / "summary.json").values():
            self.assertEqual(sum(row["counts"].values()), 701)
        # Exercise the mixed report through the full reader, including strict replay.
        results = load(root / "after/cold/results.json")["functions"]
        failed = "test_zextload_global_v2i16_from_2"
        part, = (p for p in files["legalize-zextload-global"]["parts"] if failed in p["functions"])
        rows = results[part["name"]]
        self.assertEqual(set(rows), set(part["functions"]))
        self.assertEqual((rows[failed]["status"], rows[failed]["direction"]), ("UNSUPPORTED", None))
        self.assertIn("failedISel", rows[failed]["reason"])
        self.assertTrue(any(row["direction"] == DIRECTION for row in rows.values()))

        # The 24-byte source load does not grant the widened load its last eight bytes.
        for space in ("global", "constant"):
            name = f"test_load_{space}_v3s64_align32"
            part, = (p for p in files[f"legalize-load-{space}"]["parts"] if name in p["functions"])
            row = results[part["name"]][name]
            self.assertEqual((row["status"], row["direction"], row["scope"], row["theorem"]),
                             ("UNKNOWN", DIRECTION, "ValueSlice", None), name)
