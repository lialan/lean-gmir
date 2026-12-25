"""Produce the final ledger from the complete matrix, its strict replays and the comparison outputs."""
from collections import Counter, defaultdict
from importlib import import_module
from pathlib import Path
import json
import math
import os
import re
import sys

from results import answer, check, load
from report import bodies
from float_captures import forms
import convert_cases
import float_core_ledger as core
from test_float_vectors import HISTORY

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "phase28"))
from record import results, workload_delta  # noqa: E402


def expected():
    """Join existing case registries by module and function. Names can repeat between modules."""
    for module in ("test_region_float", "test_region_arith", "test_region_fused", "test_region_convert",
                   "test_fastmath", "test_float_modes"):
        for name, case in import_module(module).CASES.items():
            yield (module, name), (case[0], case[-1])
    for name, case in import_module("test_float_minmax").CASES.items():
        yield ("test_float_minmax", name), (case[0], case[3])
    for name in ("scalar", "scalar_flush", "vector", "vector_flush"):
        yield ("shared_fmad", name), ([], "REFUTED")
    for name, (_, _, want) in convert_cases.GUARDED.items():
        yield ("contexts", name), (["29C07.guarded"], None if name == "guarded_phi" else want)
    for direction in ("forward", "reverse"):
        yield ("history_" + direction, HISTORY), (["29D04." + direction], "UNSUPPORTED")
    mapping = defaultdict(list)
    for (key, sub), kinds in core.FROZEN.items():
        for names in kinds.values():
            for name in names:
                mapping[name].append(key + "." + sub)
    for name, pair in core.CASES.items():
        yield ("core", name), (mapping[name], "PROVED" if pair[2] else "REFUTED")


def index(doc, cases, directory, manifests, module, expected, seen, segment=None, *, times=None):
    report = load(directory / "report.json")
    rows = report["functions"]
    hashes = [report[s]["sha256"] for s in ("base", "head")]
    sides = [bodies(directory / "snapshots" / sha, sha) for sha in hashes]
    again = {Path(m["evidence"]).name.split("-", 1)[1]: m for m in manifests}
    check(len(again) == len(manifests) and again.keys() <= rows.keys(), directory)
    if times is None and segment is None:
        times = [float((directory.parent / "seconds").read_text())]
    elif segment is not None:
        metadata = [segment / (module + suffix) for suffix in (".json", ".replay.json")]
        check(all(p.is_file() for p in metadata), ("missing capture timing", module))
        times = [load(p)["seconds"] for p in metadata]
    check(all(type(t) in (float, int) and math.isfinite(t) and t >= 0 for t in times), (module, times))
    seconds = sum(times)
    for name, row in rows.items():
        key = module, name
        refs, want = expected.get(key, ([], None))
        verdict = row["status"]
        m = again.get(name, {})
        item = dict(module=module, function=name, batchSeconds=seconds, actual=verdict, reason=row.get("reason"),
                    assumptions=row.get("assumptions"), direction=row.get("direction"),
                    target=report["base"]["subtargets"].get(name), triple=report["base"]["triple"],
                    inputs=hashes, output=str(directory),
                    opcodes=sorted({op for side in sides for line in side.get(name, [])
                                    for op in re.findall(r"\bG_[A-Z0-9_]+\b", line)}),
                    replay=m.get("status"), claim=row.get("function"))
        if key in expected:
            if want in ("PROVED", "REFUTED", "UNSUPPORTED"):
                check(verdict == want, (key, want, verdict))
            else:
                check(verdict not in ("PROVED", "REFUTED"), (key, verdict))
            seen.add(key)
        if verdict in ("PROVED", "REFUTED"):
            f, g = row["function"], m.get("function") or {}
            check(m.get("status") == "ACCEPTED" and row["scope"] == "Function" and f["theorem"]
                  and row["direction"] == "new_refines_old" and row.get("assumptions") == g.get("assumptions")
                  and f["status"] == m["claim"]["status"] == g["status"] == verdict
                  and f["theorem"] == g["theorem"] and f.get("inputs") == g.get("inputs"), key)
            evidence = directory / "evidence" / Path(m["evidence"]).name
            item["checkerDeps"] = load(evidence / "manifest.json")["checkerDeps"]
            item["evidence"] = str(evidence)
        else:
            check((row.get("function") or {}).get("status") not in ("PROVED", "REFUTED"), key)
        for ref in refs:
            if ref != "E":
                cases[ref].setdefault("results", []).append(len(doc["observations"]))
        doc["observations"].append(item)


def join_shards(logs):
    """Require the actual groups and logs of every runner before counting any claims."""
    jobs = []
    compilers = set()
    for shard in range(16):
        status = (logs / f"status-{shard}").read_text().strip()
        check(status == "success", ("matrix shard", shard, status))
        lines = (logs.parent / f"compilers-{shard}").read_text().splitlines()
        pin, capture = (line.split()[0] for line in lines)
        compilers.add((pin, capture))
        part = (logs / f"jobs-{shard}").read_text().splitlines()
        check(part, ("empty matrix shard", shard))
        jobs.extend(part)
    check(sorted(jobs) == sorted((logs / "expected").read_text().splitlines()), "incomplete or duplicated matrix")
    for job in jobs:
        path = logs / (job.split()[0] + ".log")
        check(path.is_file(), path)
    check(len(compilers) == 1, "different compiler builds across shards")
    (logs / "jobs").write_text("\n".join(jobs) + "\n")
    return dict(model=pin, capture=capture)


def verify_tests(cases, logs, *, extra=()):
    found, lean = results(logs)
    jobs = (logs / "jobs").read_text().split()
    passed = {".".join(k) for k, v in found.items() if v == "ok"}
    required = {test for test in jobs if test.startswith(("test_float_", "test_region_float.", "test_fastmath.",
                "test_region_arith.", "test_region_convert.", "test_region_fused.", "test_region_fastmath."))}
    required.update(extra)
    check(required and not required - passed, sorted(required - passed))
    check("RegionFloatUnary" in lean, lean)
    for key, case in cases.items():
        check(case["evidence"], key)
        for ref in case["evidence"]:
            if ref.startswith("test_"):
                check(any(n == ref or n.startswith(ref + ".") for n in passed), (key, ref))
    print(len(required), "FP methods, all passed", flush=True)


def target_cases(doc, want, name, verdicts):
    for n, status in verdicts.items():
        refs = [r for demo in doc["demonstrations"] if demo["pair"] == name and n in demo["functions"] for r in demo["cases"]]
        if name not in ("scalar", "joined"):
            refs += ["29D11.replay", "29D11." + {"trip": "combiner", "mad": "legalizer", "arm": "other_target"}[name.split("-")[0]]]
            if name.endswith("-wrong"):
                refs.append("29D11.mutant")
        want[name, n] = refs, status


def record_ci(work):
    """Read this CI run only. Build the artifact beside the reports, never in the source tree."""
    import proof
    import report

    doc = load(HERE / "ledger.json")
    cases = {k + "." + c: v for k, i in doc["items"].items() for c, v in i["cases"].items()}
    check(len(doc["items"]) == 58 and len(cases) == 216, "scope")
    compilers = join_shards(work / "logs")
    verify_tests(cases, work / "logs", extra=["test_memory.AddressEnd.test_frame_read_extent"])
    doc["observations"] = []
    want, seen = dict(expected()), set()
    check(len(want) == 1924 and sum(v in report.BASES for _, v in want.values()) == 1620, "production registry")
    boundary = {key for key, (refs, _) in want.items() if "E" in refs}
    check(len(boundary) == 38, "section E registry")
    targets = load(HERE / "targets.json")
    for name, verdicts in targets["expected"].items():
        if name not in ("arm", "arm-wrong"):
            target_cases(doc, want, name, verdicts)
    for directory in sorted((work / "claims").iterdir()):
        module = directory.name.rsplit("-", 1)[0]
        if module.startswith("release_"):
            module = module.removeprefix("release_")
            row = load(directory / "out/report.json")
            for side, key in (("before", "base"), ("after", "head")):
                check(row[key]["sha256"] == targets["files"][f"{module}.{side}.mir"], module)
        index(doc, cases, directory / "out", load(directory / "strict.json"), module, want, seen)
    check(not want.keys() - seen, sorted(want.keys() - seen))
    for row in doc["observations"]:
        if (row["module"], row["function"]) in boundary:
            check(row["actual"] == "UNSUPPORTED" and row["reason"], row["function"])
    measured = work / "measurements"
    for kind in ("corpus", "perf"):
        folder = measured / kind
        runs = load(folder / "runs.json")["runs"]
        suffix = ".replay" if kind == "corpus" else "-replay"
        names = [n for n in runs if not n.endswith(suffix)]
        check(len(names) == (81 if kind == "corpus" else 4), kind)
        for name in names:
            again = name + suffix
            check(not runs[name]["code"], name)
            if runs[again]["code"]:
                check(kind == "corpus" and runs[again]["code"] == 1 and report.nothing_to_replay(folder, name), name)
                manifests = []
            else:
                lines = (folder / (again + ".log")).read_text().splitlines()
                replay, = [json.loads(x) for x in lines if x.startswith("{")]
                check(replay["status"] == "ACCEPTED", again)
                manifests = replay["manifests"]
            index(doc, cases, folder / name, manifests, kind + "/" + name, want, seen,
                  times=[runs[n]["seconds"] for n in (name, again)])
    deps = proof.checker_digest()
    claims = [r for r in doc["observations"] if r["actual"] in report.BASES]
    check(claims and all(r["checkerDeps"] == deps for r in claims), "mixed checker dependencies")
    release = doc["release"]
    elapsed, peak = (work / "build.txt").read_text().split()
    release.update(checkerDeps=deps, ci="Matrix passed", decision="Pending release review",
                   statusRule="Current matrix results. Only archiveCounts and archive refer to prior runs.")
    release["strict"].update(status="PASS", acceptedOnThisChecker=len(claims), total=len(claims))
    release["sectionE"]["status"] = "PASS"
    for group in release["groups"].values():
        group["status"] = "PASS"
    doc["finalRun"] = dict(commit=os.environ["GITHUB_SHA"], run=os.environ["GITHUB_RUN_ID"], compilerSHA256=compilers,
                           build=dict(seconds=float(elapsed), peakKB=int(peak)),
                           attempt=os.environ["GITHUB_RUN_ATTEMPT"], performance=load(measured / "perf/runs.json"),
                           workload=load(measured / "denominators.json"), changes="measurements/changes.csv")
    finish(doc, cases, seen, work / "ledger.json")


def record(logs, work, inputs, raw, prior, output):
    doc = load(HERE / "ledger.json")
    cases = {k + "." + c: v for k, i in doc["items"].items() for c, v in i["cases"].items()}
    check(len(cases) == 216, len(cases))
    verify_tests(cases, logs)
    workload_delta(prior / "d28", prior / "release")
    measured = load(work / "perf/runs.json")
    doc["finalRun"].update(compiler=load(inputs / "compiler.json"), regression=str(logs),
                           performance=measured, comparisons=str(work / "comparison.txt"))
    doc["observations"] = []
    want, seen = dict(expected()), set()
    for directory in sorted((work / "claims").iterdir()):
        index(doc, cases, directory / "out", load(directory / "strict.json"),
              directory.name.split("-")[0], want, seen)
    check(not want.keys() - seen, sorted(want.keys() - seen))
    captures = load(inputs / "expected.json")
    for name, verdicts in captures.items():
        code, replay = answer(raw / (name + ".replay"))
        check(not code and replay["status"] == "ACCEPTED", name)
        target_cases(doc, want, name, verdicts)
        index(doc, cases, raw / name / "out", replay["manifests"], name, want, seen,
              Path(".build/segments/D-comparisons.capture"))
    check(not want.keys() - seen, sorted(want.keys() - seen))
    finish(doc, cases, seen, output)


def finish(doc, cases, seen, output):
    for demo in doc["demonstrations"]:
        check(all((demo["pair"], n) in seen for n in demo["functions"]), demo)
        demo["status"] = "PASS"
    for key, case in cases.items():
        check(case["status"] == "PASS" or key.startswith("29D") and case["status"] == "NOT RUN", key)
        for kind, verdict in (("P", "PROVED"), ("R", "REFUTED")):
            if kind in case["kind"].split():
                check(any(doc["observations"][i]["actual"] == verdict for i in case.get("results", [])), (key, kind))
        case["status"] = "PASS"
    inventory = load(HERE / "forms.json")
    doc["opcodeCoverage"] = {}
    for op in inventory["opcodes"]:
        entries = [name for name, opcode, form in forms(inventory) if op == opcode and form["status"] == "mandatory"]
        indices = {status: [i for i, r in enumerate(doc["observations"]) if op in r["opcodes"] and r["actual"] == status]
                   for status in ("PROVED", "REFUTED")}
        check(entries and all(indices.values()), (op, indices))
        doc["opcodeCoverage"][op] = dict(typedPrograms=entries, functions=indices)
    check(sum(len(x["typedPrograms"]) for x in doc["opcodeCoverage"].values()) == 822, "mandatory forms")
    doc["groups"] = {stage: [key for key, item in doc["items"].items() if item["stage"] == stage]
                     for stage in sorted({item["stage"] for item in doc["items"].values()})}
    counts = Counter(r["actual"] for r in doc["observations"] if r["actual"] in ("PROVED", "REFUTED"))
    doc["finalRun"]["strict"] = counts
    output.write_text(json.dumps(doc, ensure_ascii=False, indent=1) + "\n")
    print("PASS", len(cases), "subcases, 5 demonstrations. Strict replays", counts)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--ci"]:
        record_ci(Path(sys.argv[2]))
    else:
        record(*map(Path, sys.argv[1:]))
