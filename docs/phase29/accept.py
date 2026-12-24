"""Produce the final ledger from the complete matrix, its strict replays and the comparison outputs."""
from collections import Counter, defaultdict
from importlib import import_module
from pathlib import Path
import json
import math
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


def index(doc, cases, directory, manifests, module, expected, seen, segment=None):
    report = load(directory / "report.json")
    rows = report["functions"]
    hashes = [report[s]["sha256"] for s in ("base", "head")]
    sides = [bodies(directory / "snapshots" / sha, sha) for sha in hashes]
    again = {Path(m["evidence"]).name.split("-", 1)[1]: m for m in manifests}
    check(len(again) == len(manifests) and again.keys() <= rows.keys(), directory)
    if segment is None:
        times = [float((directory.parent / "seconds").read_text())]
    else:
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
            check(m.get("status") == "ACCEPTED" and row["scope"] == "Function"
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


def verify_tests(cases, logs):
    found, lean = results(logs)
    jobs = (logs / "jobs").read_text().split()
    passed = {".".join(k) for k, v in found.items() if v == "ok"}
    required = {test for test in jobs if test.startswith(("test_float_", "test_region_float.", "test_fastmath.",
                "test_region_arith.", "test_region_convert.", "test_region_fused."))}
    check(required and not required - passed, sorted(required - passed))
    check("RegionFloatUnary" in lean, lean)
    for key, case in cases.items():
        check(case["evidence"], key)
        for ref in case["evidence"]:
            if ref.startswith("test_"):
                check(any(n == ref or n.startswith(ref + ".") for n in passed), (key, ref))
    print(len(required), "FP methods, all passed", flush=True)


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
        for n, status in verdicts.items():
            refs = [r for demo in doc["demonstrations"] if demo["pair"] == name and n in demo["functions"] for r in demo["cases"]]
            if name not in ("scalar", "joined"):
                refs += ["29D11.replay", "29D11." + {"trip": "combiner", "mad": "legalizer", "arm": "other_target"}[name.split("-")[0]]]
                if name.endswith("-wrong"):
                    refs.append("29D11.mutant")
            want[name, n] = refs, status
        index(doc, cases, raw / name / "out", replay["manifests"], name, want, seen,
              Path(".build/segments/D-comparisons.capture"))
    check(not want.keys() - seen, sorted(want.keys() - seen))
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
    record(*map(Path, sys.argv[1:]))
