"""Run the public native backend on all files in the frozen LLVM census.

The historical 'supported' column selected inputs for an old scalar importer.
This harness reports what the current executable actually covers, separately
from the historical selection. A successful import alone is not a proof.
"""
import argparse
import collections
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
CENSUS = ROOT / "tests/gmir/fixtures/24.0.0git/census.json"
# The input has a COPY of a pointer from VGPR to SGPR. The pointer can be different in each lane, so the AMDGPU bank rule refuses it.
REFUSED = {"replaceRegWith_requires_copy": "lane-varying input to scalar bank"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--proof", action="store_true")
    parser.add_argument("--llvm", type=Path, default=ROOT / ".build/llvm/src")
    parser.add_argument("--historical", type=Path, help="LLVM PR 241191 fix input with the missing control")
    parser.add_argument("--file", action="append", metavar="NAME",
                        help="run one LLVM filename, including its suffix (repeatable)")
    args = parser.parse_args()
    cases = collections.defaultdict(set)
    for row in json.loads(CENSUS.read_text())["supported"]:
        cases[row["file"]].add(row["function"])
    if len(cases) != 35 or sum(map(len, cases.values())) != 152:
        raise ValueError("different frozen census")
    if args.file:
        selected = set(args.file)
        unknown = selected - {Path(path).name for path in cases}
        if unknown:
            parser.error(f"unknown census files: {sorted(unknown)}")
        cases = {path: names for path, names in cases.items() if Path(path).name in selected}
    # The LLVM release build accepts numeric rule IDs only. Verify that
    # the generated table agrees with the driver's pin before any capture.
    table = ROOT / ".build/llvm/out/lib/Target/AMDGPU/AMDGPUGenPostLegalizeGICombiner.inc"
    if "Combiner Rule #361: simplify_demanded_bits;" not in table.read_text():
        raise ValueError("different combiner rule numbering")
    args.output.mkdir(parents=True)
    native = Path(os.environ.get("MIR_BUILD", ROOT / ".build/mir")).resolve()
    gmir = ROOT / ".lake/build/bin/gmir" if args.proof else native / "gmir-native"
    env = dict(os.environ, GMIR_MIR_ENGINE="native", LLC=str(native / "mir-llc"))
    if not args.proof:
        env["PATH"] = "/missing"
    rows = []
    errors = []
    diagnostics = []

    def collect(result, phase):
        for line in result.stderr.split("\n"):
            if line.startswith("mir-diagnostic: "):
                record = json.loads(line.removeprefix("mir-diagnostic: "))
                diagnostics.append(dict(record, phase=phase))

    jobs = [(path, names.copy(), args.llvm / path, "pin") for path, names in sorted(cases.items())]
    control = "shl_and_positive_control"
    if args.historical and any(control in names for names in cases.values()):
        meta = json.loads((ROOT / "tests/gmir/fixtures/pr-241191/fix.json").read_text())
        if hashlib.sha256(args.historical.read_bytes()).hexdigest() != meta["files"]["input.mir"]:
            raise ValueError("wrong historical MIR")
        (source, selected, _, _), = [job for job in jobs if control in job[1]]
        selected.remove(control)
        jobs.append((source, {control}, args.historical.resolve(), meta["inputRevision"]))
    for path, names, src, rev in jobs:
        out = args.output / (src.stem if rev == "pin" else "historical")

        def call(*argv):
            return subprocess.run([gmir, *argv], env=env, cwd=ROOT, text=True,
                                  capture_output=True, errors="replace", timeout=2400)
        run = call("pass", src, "--forward", "--output", out, *([] if args.proof else ["--diff-only"]))
        collect(run, "pass")
        if run.returncode not in (0, 4):
            errors.append([path, run.returncode, run.stderr])
            continue
        doc = json.loads(run.stdout)
        if doc["engine"] != "llvm-cpp":
            raise RuntimeError("backend selection")
        check = call("replay", "--strict", "--evidence", out)
        if check.returncode or json.loads(check.stdout)["status"] != "ACCEPTED":
            collect(check, "replay")
            errors.append([path, "replay", check.stderr])
            continue
        seen = set()
        for job in doc["runs"]:
            folder = out / job.get("directory", "")
            request = json.loads((folder / "request.json").read_text())
            if "combiner" not in request["pass"]:
                continue
            for fn, record in job["functions"].items():
                if fn not in names:
                    continue
                if fn in seen:
                    errors.append([path, fn, "duplicate function"])
                seen.add(fn)
                binding = json.loads((folder / f"binding-{record['index']}.json").read_text())
                structure = record["structural"]
                if structure["gaps"] or not structure["regions"] or not structure["ports"]:
                    errors.append([path, fn, "incomplete structural coverage", structure])
                if fn in REFUSED:
                    if (binding["kind"], binding.get("reason")) != ("UNSUPPORTED", REFUSED[fn]):
                        errors.append([path, fn, "different answer", binding["kind"], binding.get("reason")])
                elif binding["kind"] in ("UNKNOWN", "UNSUPPORTED", "NO_GMIR_CHANGE"):
                    errors.append([path, fn, "missing binding", binding["kind"]])
                rows.append(dict(file=path, source=rev, function=fn, status=record["status"],
                                 structural=structure,
                                 directory=str(folder.relative_to(args.output)), index=record["index"],
                                 kind=binding["kind"], reason=record.get("reason", binding.get("reason"))))
            # The original census used the first combiner RUN of each file.
            break
        if names != seen:
            errors.append([path, "missing changes", sorted(names - seen)])
        print(src.stem, len(seen), "/", len(names), flush=True)
    summary = dict(scope="focused" if args.file else "full",
                   selected=sum(map(len, cases.values())), files=len(cases),
                   diagnosticCodes=collections.Counter(r["code"] for r in diagnostics),
                   regions=sum(r["structural"]["regions"] for r in rows),
                   ports=sum(r["structural"]["ports"] for r in rows),
                   status=collections.Counter(r["status"] for r in rows),
                   bindings=collections.Counter(r["kind"] for r in rows))
    (args.output / "summary.json").write_text(json.dumps(
        dict(summary=summary, errors=errors, diagnostics=diagnostics, rows=rows), indent=2) + "\n")
    print(summary, errors)
    return int(bool(errors))


if __name__ == "__main__":
    sys.exit(main())
