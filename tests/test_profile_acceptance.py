"""Phase 2.10 D. Preserve the complete before/after inputs and read only finished captures."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest

import command_time
import legal_mir
import native_report
import region_fixtures as fx
import profile_baseline
import region_capture
import region_pointer
import verdicts
from docs.phase28 import workloads
from slots import limit

ROOT = fx.ROOT
DOCS = ROOT / "docs/phase210"
CI = ROOT / ".build/phase20/ci"
FIXTURES = ROOT / "tests/gmir/fixtures"
PIN = "37a1706d0eac1774701a0a44d9fb4fa542f56fde"


def load(path):
    return json.loads(path.read_bytes())


def save(path, doc):
    path.write_text(json.dumps(doc, indent=1, sort_keys=True) + "\n")


def capture(checkout, source, dest, cache, jobs, timed=False):
    env = dict(os.environ, GMIR_COMPOSERS="1", GMIR_CACHE=str(cache / "local"),
               GMIR_CHUNK_CACHE=str(cache / "chunks"))
    commands = verdicts.plan(jobs, source, True)
    dest.mkdir(parents=True)
    if timed:
        for name, command in commands.items():
            command["argv"] = command_time.prefix(dest / (name + ".seconds"), "%e") + command["argv"]
    verdicts.capture_commands(checkout, commands, dest, 1 if timed else limit(), env)


def workload_inputs(root):
    # Use the same source path for both products. Only the captured files are read thereafter.
    llvm = root / "llvm"
    for row in workloads.registry():
        path = llvm / row["source"]
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(subprocess.check_output(["git", "-C", os.environ["LLVM_SRC"], "show", PIN + ":" + row["source"]]))
        if workloads.sha(path.read_bytes()) != row["capture"]["source"]:
            raise ValueError("LLVM source changed: " + row["name"])
    workloads.inputs(root, llvm, fx.LLC)
    jobs = {}
    for name, command in load(root / "commands.json").items():
        if "after" not in command:
            jobs[name] = dict(command=command["argv"][1:-2])
    return jobs


def corpus_inputs(root):
    jobs = {}
    corpus = FIXTURES / "corpus5.tar.xz"
    if workloads.sha(corpus.read_bytes()) != load(DOCS / "baseline.json")["corpus"]:
        raise ValueError("changed historical corpus")
    with tarfile.open(corpus) as archive:
        archive.extractall(root / "historical", filter="data")
    pairs = sorted((root / "historical").glob("*/before.mir"))
    if len(pairs) != 81:
        raise ValueError("incomplete corpus")
    for path in pairs:
        jobs["history-" + path.parent.name] = dict(command=["diff", str(path), str(path.with_name("after.mir")), "--forward"])

    return jobs


def control_inputs(root):
    import float_verdicts
    import test_region_convert
    jobs = {}

    def pair(name, texts, verify=None):
        paths = [root / f"{name}.{s}.mir" for s in ("before", "after")]
        for path, text in zip(paths, texts, strict=True):
            if verify and (error := verify(text)):
                raise ValueError(f"{path}: {error}")
            path.write_text(text)
        jobs[name] = dict(command=["diff", *map(str, paths), "--forward"])

    history = FIXTURES / "pr-241191"
    for build in ("parent", "fix"):
        meta = load(history / (build + ".json"))
        log = (history / (build + ".log")).read_text().rstrip("\n") + "\n" * meta["snapshotTrailingNewlines"]
        frames = region_capture.instances(region_capture.frames(log))
        header = (history / "module.mir").read_text()
        if (workloads.sha(log.encode()) != meta["files"]["snapshots.log"] or
                workloads.sha(header.encode()) != meta["moduleSHA256"] or len(frames) != 15):
            raise ValueError("changed historical capture: " + build)
        pair(build, [header + "".join(f[s] for f in frames) for s in ("before", "after")])
    fp = {k: test_region_convert.CASES[k] for k in ("twice_bf16", "trip_f32_f64")}
    pair("fp", float_verdicts.modules(fp), float_verdicts.rejected)

    def verify(text):
        return legal_mir.errors(fx.LLC, text)

    pair("loop", [fx.saved("count-mask")[s] for s in ("before", "after")], verify)
    pair("controls", [(FIXTURES / "memory/packing" / f"controls.{s}.mir").read_text() for s in ("before", "after")], verify)
    return jobs


def read_run(checkout, source, where):
    args = argparse.Namespace(inputs=source, outputs=where / "out", out=where / "read",
                              only="", replay=True, checkout=checkout)
    if verdicts.read(args):
        raise ValueError("incomplete comparison or unbound evidence")
    result = load(args.out / "verdicts.json")
    for name, row in result.items():
        if not row["answer"].get("functions"):
            row["stderr"] = (args.outputs / name / "stderr").read_text(errors="replace").strip()
    return result


def rejection(job, row):
    if row["answer"].get("functions"):
        return None
    message = row.get("stderr", "").strip()
    # Both checkers print INVALID_INPUT as JSON on stdout.
    if not message and row["code"] == 2 and row["answer"].get("status") == "INVALID_INPUT":
        message = row["answer"].get("reason", "").strip()
    if (not job.startswith("history-") or row["code"] not in (1, 2) or not message or
            "Traceback (most recent call last)" in message or verdicts.stated(row["answer"])):
        raise ValueError(f"{job}: unexplained empty function table")
    return dict(code=row["code"], reason=message)


def transitions(old, new):
    """One record per function, even for unchanged verdicts and withdrawn witnesses replaced by new ones."""
    if not old or old.keys() != new.keys():
        raise ValueError("different jobs")
    rows = []
    for job in old:
        left, right = old[job], new[job]
        a, b = (row["answer"].get("functions", {}) for row in (left, right))
        rejected = {tag: error for tag, row in (("old", left), ("new", right))
                    if (error := rejection(job, row))}
        if not rejected and a.keys() != b.keys():
            raise ValueError("different functions: " + job)
        for name in sorted(a.keys() | b.keys()) or [None]:
            before = a.get(name, dict(status="REJECTED"))
            after = b.get(name, dict(status="REJECTED"))
            was, now = before["status"], after["status"]
            x, y = (row.get("function") or {} for row in (before, after))
            physical = {v["location"] for v in (after.get("entry") or {}).get("inputs", [])
                        if v.get("origin") == "physicalLiveIn"}
            # Aperture-independent refutations quantify over the hardware parameters.
            fixed = {k for k in physical if k.startswith(region_pointer.FIXED)}
            slots = physical - fixed
            missing = sorted(slots - x["inputs"].keys()) if was == "REFUTED" else []
            reason = after.get("reason") or y.get("reason")
            if rejected:
                reason = " | ".join(f"{side}: {r['reason']}" for side, r in rejected.items())
            elif missing:
                reason = "Withdrawn physical poison witness. Missing defined bits for " + ", ".join(missing)
            elif was in workloads.CLAIMS and was != now and not (isinstance(reason, str) and reason.strip()):
                raise ValueError(f"{job}/{name}: lost {was} to {now}")
            elif was != now and not reason:
                reason = y.get("theorem") or now
            if now in workloads.CLAIMS:
                if after.get("scope") != "Function" or not y.get("theorem") or y["status"] != now:
                    raise ValueError(f"{job}/{name}: missing function evidence")
                if now == "REFUTED" and fixed.intersection(y["inputs"]):
                    raise ValueError(f"{job}/{name}: selected aperture")
                if now == "REFUTED" and not slots <= y["inputs"].keys():
                    raise ValueError(f"{job}/{name}: missing physical input")
            elif missing and now != "UNKNOWN":
                raise ValueError(f"{job}/{name}: withdrawal without a new certificate")
            rows.append(dict(job=job, function=name, old=was, new=now, oldTheorem=x.get("theorem"),
                             newTheorem=y.get("theorem"), reason=reason, missing=missing, rejected=rejected, fixed=sorted(fixed),
                             oldScope=before.get("scope"), newScope=after.get("scope"),
                             oldDirection=before.get("direction"), newDirection=after.get("direction"),
                             oldEntryPolicy=before.get("entryPolicy"), newEntryPolicy=after.get("entryPolicy"),
                             before=before.get("contractHash"), after=after.get("contractHash")))
    return rows


def profile(where, jobs):
    totals, details, budgets = Counter(), {}, {}
    for name in jobs:
        out = where / "out" / name / "out"
        clock, = map(json.loads, (out / "timing.jsonl").read_text().splitlines())
        cache = load(out / "report.json")["cache"]
        budgets[name] = {p.parent.name: load(p)["budget"] for p in sorted(out.glob("evidence/*/manifest.json"))}
        if not budgets[name]:
            raise ValueError(f"{name}: missing budget")
        wall, replay = [round(float((where / "out" / (n + ".seconds")).read_text()) * 1000)
                        for n in (name, name + ".replay")]
        details[name] = dict(wall=wall, replay=replay, total=wall + replay, hits=cache["hits"], misses=cache["misses"],
                             **{k: clock[k] or 0 for k in ("prove_ms", "compose_ms", "lean_elab_ms", "library_check_ms",
                                                         "discover_ms", "cache_ms", "parse_ms", "graph_ms")})
        totals.update(details[name])
    requests = totals["hits"] + totals["misses"]
    return dict(totals=dict(totals), budgets=budgets, hitRate=totals["hits"] / requests if requests else None, jobs=details)


def compare_time(previous, current):
    if previous["budgets"] != current["budgets"]:
        raise ValueError("different functions or solver budgets")
    delta = {k: current["totals"][k] - v for k, v in previous["totals"].items()}
    ratio = delta["total"] / previous["totals"]["total"]
    result = dict(baseline=previous, current=current, growth=ratio, delta=delta)
    if ratio > .05:
        # Elaboration and library checks are nested in the product stages.
        stages = ("prove_ms", "compose_ms", "discover_ms", "cache_ms", "parse_ms", "graph_ms", "replay")
        changes = {k: delta[k] for k in stages}
        changes["other_and_startup"] = delta["total"] - sum(changes.values())
        by_job = {n: v["total"] - previous["jobs"][n]["total"] for n, v in current["jobs"].items()}
        stage = max(changes, key=changes.get)
        result["investigation"] = dict(largestStage=stage, stageGrowthMs=changes,
                                        largestJob=max(by_job, key=by_job.get), byJobMs=by_job,
                                        nestedLeanMs=delta["lean_elab_ms"], nestedLibraryMs=delta["library_check_ms"],
                                        extraMisses=delta["misses"])
        result["investigation"]["reason"] = {
            "prove_ms": "Local proof search and checking. Compare misses and Lean time under the narrower domain.",
            "compose_ms": "Function construction and checking under the derived entry predicate.",
            "discover_ms": "Relation discovery before checking the local proofs.",
            "cache_ms": "Cache lookup and validation under the bound profile.",
            "parse_ms": "Reading the two snapshots.",
            "graph_ms": "Deriving graphs and live-in origins.",
            "replay": "Independent reconstruction and checking of function evidence.",
            "other_and_startup": "Process startup and work outside the reported proof stages.",
        }[stage]
    return result


class Ledger(unittest.TestCase):
    def test_plan(self):
        ranges = [(15, 20), (43, 47), (55, 57), (65, 71), (79, 88), (146, 149), (159, 165), (171, 176),
                  (190, 194), (209, 212), (216, 222), (240, 243), (268, 271), (277, 283), (321, 326)]
        expected = [f"210-L{k}" for a, b in ranges for k in range(a, b + 1)]
        ledger = load(DOCS / "ledger.json")
        self.assertEqual([r["id"] for r in ledger["rows"]], expected)
        plan = (DOCS / "plan.md").read_text()
        self.assertIn(ledger["planSHA256"], plan)
        self.assertFalse(list(DOCS.glob("ledger-*.json")))
        for row in ledger["rows"]:
            self.assertIn("| " + row["id"] + " |", plan)
            self.assertIn(row["state"], ("integrated", "checked"))
            self.assertTrue(row["owner"] and row["evidence"])
            for item in row["evidence"]:
                self.assertTrue((ROOT / item.split("#")[0]).is_file(), item)


class Comparisons(unittest.TestCase):
    def test_command_measurement(self):
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / "command usage"
            prefix = command_time.prefix(output, "%e %U %S %M")
            result = subprocess.run([*prefix, sys.executable, "-IS", "-c", "print(42); raise SystemExit(7)"],
                                    capture_output=True, text=True)
            self.assertEqual((result.returncode, result.stdout, result.stderr), (7, "42\n", ""))
            elapsed, user, system, peak = output.read_text().split()
            self.assertGreaterEqual(min(map(float, (elapsed, user, system))), 0)
            self.assertGreater(int(peak), 0)
            measured = subprocess.run([*command_time.prefix(output, "json"), sys.executable, "-IS", "-c",
                                       "raise SystemExit(7)"])
            row = load(output)
            self.assertEqual((measured.returncode, row["code"]), (7, 7))
            self.assertGreater(row["peakKB"], 0)
            self.assertGreaterEqual(min(row["cpu"], row["seconds"]), 0)

    def test_loss_and_rejection(self):
        def record(**row):
            return {"history-pair": dict(code=0, answer=dict(functions=dict(f=row)))}
        old = record(status="PROVED", function=dict(status="PROVED", theorem="old"))
        lost = record(status="UNKNOWN", function=dict(reason="missing memory premise"))
        self.assertEqual(transitions(old, lost)[0]["reason"], "missing memory premise")
        with self.assertRaisesRegex(ValueError, "lost PROVED"):
            transitions(old, record(status="UNKNOWN"))
        rejected = {"history-pair": dict(code=2, answer={}, stderr="incompatible targets")}
        for left, right in ((old, rejected), (rejected, lost), (rejected, rejected)):
            row, = transitions(left, right)
            self.assertIn("incompatible targets", row["reason"])
            self.assertIn("REJECTED", (row["old"], row["new"]))
        invalid = dict(code=2, answer=dict(status="INVALID_INPUT", reason="malformed input"), stderr="")
        self.assertEqual(rejection("history-pair", invalid)["reason"], "malformed input")
        with self.assertRaisesRegex(ValueError, "empty function table"):
            rejection("history-pair", dict(invalid, answer=dict(status="INVALID_INPUT")))
        with self.assertRaisesRegex(ValueError, "missing function evidence"):
            transitions(rejected, record(status="PROVED"))
        with self.assertRaisesRegex(ValueError, "empty function table"):
            transitions(old, {"history-pair": dict(code=0, answer={})})


def cpu_info():
    if platform.system() == "Darwin":
        return subprocess.check_output(["/usr/sbin/sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
    return Path("/proc/cpuinfo").read_text().split("\n\n")[0]


def compare(root, make_inputs, timed=False):
    identity = load(DOCS / "baseline.json")
    past = profile_baseline.BASE
    if load(past / "identity.json") != identity:
        raise ValueError("different baseline product")
    source = root / "inputs"
    source.mkdir(parents=True)
    jobs = make_inputs(source)
    save(source / "jobs.json", jobs)
    save(root / "environment.json", dict(identity, machine=platform.uname()._asdict(),
                                         cpu=cpu_info(),
                                         toolchain=(ROOT / "lean-toolchain").read_text(), llvm=PIN,
                                         current=os.getenv("GITHUB_SHA"), jobs=limit(), performanceJobs=1,
                                         threads=os.environ["LEAN_NUM_THREADS"], composers=1))
    answers, stats = {}, {}
    with tempfile.TemporaryDirectory() as tmp:
        for tag, checkout in (("before", past), ("after", ROOT)):
            here = root / tag
            capture(checkout, source, here / "out", Path(tmp) / ("cache-" + tag), jobs)
            answers[tag] = read_run(checkout, source, here)
            if timed:
                stats[tag] = {}
                for state in ("cold", "warm"):
                    dest = root / "performance" / tag / state
                    capture(checkout, source, dest / "out", Path(tmp) / ("perf-" + tag), jobs, timed=True)
                    repeat = read_run(checkout, source, dest)
                    if any(r["old"] != r["new"] for r in transitions(answers[tag], repeat)):
                        raise ValueError("timed verdict changed")
                    stats[tag][state] = profile(dest, jobs)
    rows = transitions(answers["before"], answers["after"])
    save(root / "functions.json", rows)
    if timed:
        save(root / "performance.json", {k: compare_time(stats["before"][k], stats["after"][k])
                                         for k in ("cold", "warm")})
    return rows


@fx.real_library_check
class Timing(unittest.TestCase):
    @native_report.retired(native_report.DOCUMENTS)
    def test_controls_and_cost(self):
        rows = compare(CI / "timing", control_inputs, timed=True)
        changed = {(r["job"], r["function"]): r["new"] for r in rows}
        self.assertEqual(changed["parent", "ushlsat_and_2"], "REFUTED")
        self.assertEqual(changed["parent", "shl_and_positive_control"], "PROVED")
        self.assertEqual(changed["fix", "ushlsat_and_2"], "NO_GMIR_CHANGE")
        self.assertEqual(changed["loop", "count_mask"], "PROVED")
        self.assertEqual(changed["fp", "twice_bf16"], "REFUTED")
        self.assertEqual(changed["fp", "trip_f32_f64"], "PROVED")


@fx.real_library_check
class Corpus(unittest.TestCase):
    @native_report.retired(native_report.DOCUMENTS)
    def test_historical_pairs(self):
        rows = compare(CI / "corpus", corpus_inputs)
        self.assertEqual(len({r["job"] for r in rows}), 81)


@fx.real_library_check
class History(unittest.TestCase):
    @native_report.retired(native_report.DOCUMENTS)
    def test_directed_comparisons(self):
        root = CI / "history"
        compare(root, workload_inputs)
        source = root / "inputs"
        for tag in ("before", "after"):
            shutil.copyfile(source / "index.json", root / tag / "index.json")
        shutil.copytree(source / "captures", root / "after/captures")
        counts, errors = workloads.judge(root / "after")
        save(root / "workloads.json", counts)
        self.assertEqual(sum(sum(r["functions"].values()) for r in counts), 701)
        self.assertFalse(errors, errors)
        self.assertEqual({r["name"] for r in counts}, {r["name"] for r in workloads.registry()})
        save(root / "workload-changes.json", list(workloads.changes(root / "before", root / "after")))


@fx.real_library_check
class Batches(unittest.TestCase):
    @native_report.retired(native_report.DOCUMENTS)
    def test_saved_function_claims(self):
        import batch_a
        import batch_b
        import batch_c
        import batch_d

        for key, module in zip("abc", (batch_a, batch_b, batch_c), strict=True):
            with self.subTest(batch=key):
                root = CI / ("batch-" + key)
                args = argparse.Namespace(inputs=root / "inputs", outputs=root / "out", read=root / "read", times=None)
                module.make_inputs(args.inputs, str(fx.LLC))
                with tempfile.TemporaryDirectory() as tmp:
                    capture(ROOT, args.inputs, args.outputs, Path(tmp), load(args.inputs / "jobs.json"))
                rows, wrong = module.measure(args)
                self.assertFalse(wrong, wrong)
                record = module.document(rows)
                save(root / "batch.json", record)
                prior = load(module.RECORD)
                comparisons = {}
                for name, current in record["cases"].items():
                    before, row = prior["cases"][name], rows[name]
                    comparison = dict(old=before, new=current, sources=row["sources"], manifest=row.get("manifest"))
                    if before.get("inputs") is not None and row.get("evidence"):
                        request = load(args.outputs / row["evidence"] / "contract.json")
                        missing = sorted(x["location"] for x in request["entry"]["inputs"]
                                         if x["origin"] == "physicalLiveIn" and x["location"] not in before["inputs"])
                        if missing:
                            comparison["reason"] = "Withdrawn witness omitted defined bits for " + ", ".join(missing)
                    comparisons[name] = comparison
                save(root / "functions.json", comparisons)
                self.assertFalse(batch_d.compare_batch(prior, record, migration=True, logs=False))
