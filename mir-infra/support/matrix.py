#!/usr/bin/env python3
"""Measure what the public `gmir` executable supports for each generic opcode, and write the support table.

    python3 -B mir-infra/support/matrix.py run --json docs/opcode-matrix.json --markdown docs/opcode-matrix.md
    python3 -B mir-infra/support/matrix.py run --only '^G_(ADD|PHI)$' --json part.json --markdown part.md
    python3 -B mir-infra/support/matrix.py run --shard 0/8 --json part-0.json
    python3 -B mir-infra/support/matrix.py join part-*.json --json docs/opcode-matrix.json --markdown docs/opcode-matrix.md
    python3 -B mir-infra/support/matrix.py list --shard 0/8
    python3 -B mir-infra/support/matrix.py render docs/opcode-matrix.json --markdown docs/opcode-matrix.md
    python3 -B mir-infra/support/matrix.py compare docs/opcode-matrix.json new.json
    python3 -B mir-infra/support/matrix.py anomalies new.json

`run` starts only `.lake/build/bin/gmir`. It needs the Lean library and the C++ driver of the same checkout. README.md in this
directory gives the meaning of the states. probes.py has the inputs.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time

import probes

ROOT = Path(__file__).resolve().parents[2]
FORMAT = "OpcodeSupport/v1"
PART = "OpcodeSupportPart/v1"
PATHS = ("rewrite", "function")
# How many probes one process gets. A process checks the Lean library one time.
BATCH = 48
# The limit for one Lean call (GMIR_LEAN_SECONDS), and the limits of a gmir process: a base and a part for each probe.
LEAN_SECONDS, BASE_SECONDS, PROBE_SECONDS = 60, 600, 30
PROVED, LICENSED, REFUTED, UNKNOWN, TIMEOUT, FAILURE = "PROVED", "LICENSED", "REFUTED", "UNKNOWN", "TIMEOUT", "TOOL_ERROR"
# The answers with a theorem.
DECIDED = PROVED, LICENSED, REFUTED
# The states of an opcode on a path, from the best to the worst.
STATES = {
    "supported": "The proof was accepted by replay. The wrong mutant, if the probe has one, was refuted and accepted by replay.",
    "sequential model": "As supported, but the verdict is about one thread. The opcode is an atomic access. The tool reads it as a load, an "
                        "operation and a store, and both sides must have the same accesses with equal attributes in the same order.",
    "proof only": "The proof was accepted by replay, but the driver found no counterexample for the wrong mutant.",
    "sequential proof only": "As proof only, but the verdict is about one thread, as for the sequential model.",
    "licensed": "The change needs a fast-math flag of the first side. The answer is `LICENSED` and names the flag, and the proof was accepted "
                "by replay.",
    "preservation only": "LLVM gives the opcode no bit-exact meaning. The tool proves only that a change keeps the operation, its operands "
                         "and its use. The proof was accepted by replay. No counterexample is possible for a wrong mutant. "
                         "For `G_ATOMICRMW_F*`, the proof is also only about one thread.",
    "pattern only": "The driver rejects the opcode in an ordinary rewrite. It accepts the opcode in one closed library pattern.",
    "unresolved": "The driver accepts the opcode, but it gave no proof.",
    "unsupported": "The driver rejects the opcode and gives a reason.",
}


class Failed(Exception):
    """A process gave no usable answer. The batch must be smaller."""

    def __init__(self, status, reason):
        super().__init__(reason)
        self.status, self.reason = status, reason


def clean(text, limit=240):
    """The first line of a reason, without paths of the machine."""
    text = next((s.strip() for s in str(text).splitlines() if s.strip()), "")
    text = re.sub(r"(?<![\w%.])(?:/[\w.@+-]+)+/([\w.@+-]+)", r"\1", text)
    # A register or function name of the probe file is no property of the product.
    text = re.sub(r"\bp\d{4}[im]\b", "probe", text)
    # The text about a core file depends on the settings of the machine.
    text = text.replace(" (core dumped)", "")
    return text if len(text) <= limit else text[:limit].rstrip() + " ..."


def diagnostics(text):
    """The records that the driver writes to stderr."""
    rows = []
    for line in text.splitlines():
        _, mark, record = line.partition("mir-diagnostic: ")
        if mark:
            try:
                rows.append(json.loads(record))
            except ValueError:
                pass
    return rows


class Runner:
    def __init__(self, gmir, work, jobs, batch, log):
        self.gmir, self.work, self.jobs, self.batch, self.log = gmir, work, jobs, batch, log
        self.engines, self.count = {}, 0

    def command(self, args, limit):
        """(exit code, stdout, stderr). A process that is too slow is stopped with its children."""
        env = dict(os.environ, GMIR_LEAN_SECONDS=str(LEAN_SECONDS))
        self.count += 1
        start = time.monotonic()
        child = subprocess.Popen([self.gmir, *map(str, args)], cwd=self.work, env=env, text=True, errors="replace",
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
        try:
            out, err = child.communicate(timeout=limit)
        except subprocess.TimeoutExpired:
            os.killpg(child.pid, signal.SIGKILL)
            child.communicate()
            raise Failed(TIMEOUT, "the process did not end in the time limit") from None
        finally:
            print(f"{time.monotonic() - start:7.1f}s exit {child.returncode} gmir {args[0]} {len(args)} arguments", file=self.log, flush=True)
        return child.returncode, out, err

    def answer(self, args, count):
        code, out, err = self.command(args, BASE_SECONDS + PROBE_SECONDS * count)
        try:
            return json.loads(out), err
        except ValueError:
            pass
        rows = diagnostics(err)
        if rows and code in (1, 2, 3):
            reason = clean(rows[-1].get("reason"))
            # LLVM's own message is in the reason of a rejected input.
            raise Failed("INVALID_INPUT", reason)
        raise Failed(FAILURE, f"exit code {code} without an answer: {clean(err) or 'no message'}")

    def split(self, rows, method):
        """The results of `method` for each row. If the driver stops for a batch, the halves run alone."""
        directory = Path(tempfile.mkdtemp(dir=self.work))
        try:
            return method(rows, directory)
        except Failed as error:
            if len(rows) == 1:
                return [dict(observed=error.status, reason=error.reason)]
        finally:
            shutil.rmtree(directory, ignore_errors=True)
        half = len(rows) // 2
        return self.split(rows[:half], method) + self.split(rows[half:], method)

    def rewrites(self, rows, directory):
        """One `gmir verify` with a file for each row. The driver replays each certificate."""
        files = []
        for row in rows:
            files.append(directory / f"{row['name']}.mir")
            files[-1].write_text(probes.rewrite(row["probe"], row["wrong"]))
        report, _ = self.answer(["verify", *files, "--output", directory / "evidence"], len(rows))
        found = {Path(r["file"]).stem: r for r in report["results"]}
        if len(found) != len(rows):
            raise Failed(FAILURE, "the report does not have each file")
        self.engines["rewrite"] = report.get("engine") or json.loads((directory / "evidence/request.json").read_text())["format"]
        return [self.result(found[row["name"]], found[row["name"]].get("replay")) for row in rows]

    def pair(self, rows, directory):
        for name, second in (("before", 0), ("after", 1)):
            (directory / f"{name}.mir").write_text(probes.module([(r["name"], r["probe"], r["wrong"]) for r in rows], second))
        return [directory / "before.mir", directory / "after.mir"]

    def reads(self, rows, directory):
        """Import and bind the pairs without a proof. It finds quickly a function that stops the driver."""
        self.answer(["diff", *self.pair(rows, directory), "--forward", "--diff-only", "--output", directory / "evidence"], len(rows))
        return [None] * len(rows)

    def functions(self, rows, directory):
        """One `gmir diff` with a function for each row, and one strict replay of its evidence."""
        evidence = directory / "evidence"
        report, err = self.answer(["diff", *self.pair(rows, directory), "--forward", "--output", evidence], len(rows))
        self.engines["function"] = report["engine"]
        found = report["runs"][0]["functions"]
        claims = [r["name"] for r in rows if found.get(r["name"], {}).get("status") in DECIDED]
        accepted = None
        if claims:
            try:
                reply, _ = self.answer(["replay", "--strict", "--evidence", evidence], len(rows))
                accepted = reply["status"]
            except Failed as error:
                if len(rows) > 1:
                    raise
                accepted = clean(f"{error.status}: {error.reason}")
        opcodes = {d.get("function"): d.get("opcode") for d in diagnostics(err)}
        results = []
        for row in rows:
            answer = found.get(row["name"]) or dict(status=FAILURE, reason="the report does not have the function")
            results.append(self.result(answer, accepted if row["name"] in claims else None, opcodes.get(row["name"])))
        return results

    @staticmethod
    def result(answer, replay, opcode=None):
        row = dict(observed=answer["status"])
        if row["observed"] in DECIDED:
            row.update(replay=replay or "none", scope=answer.get("scope"))
            if row["observed"] == LICENSED:
                row["licence"] = answer["licence"]["flags"]
            # The claim is about each possible value of these operations.
            if answer.get("opaque"):
                row["preservation"] = answer["opaque"]
            if atomics := answer.get("atomics"):
                row["sequential"] = True
                # The value that such an operation writes is not known.
                if atomics.get("open"):
                    row["preservation"] = atomics["open"]
        else:
            row["reason"] = clean(answer.get("reason") or "no reason")
            if opcode:
                row["reason"] += f" (at {opcode})"
        return row

    def measure(self, rows, path):
        """Put the result into each row."""
        # The rows of one opcode go to different batches, so each batch has quick and slow proofs.
        count = -(-len(rows) // self.batch)
        batches = [rows[k::count] for k in range(count)]
        with ThreadPoolExecutor(self.jobs) as pool:
            if path == "function":
                # Separate first the functions that stop the driver, so no proof runs two times.
                checked = list(pool.map(lambda b: self.split(b, self.reads), batches))
                for batch, results in zip(batches, checked, strict=True):
                    for row, result in zip(batch, results, strict=True):
                        row.update(result or {})
                batches = [good for b in batches if (good := [r for r in b if "observed" not in r])]
            method = self.functions if path == "function" else self.rewrites
            for batch, results in zip(batches, pool.map(lambda b: self.split(b, method), batches), strict=True):
                for row, result in zip(batch, results, strict=True):
                    row.update(result)


def accepted(row, status):
    return row["observed"] == status and row.get("replay") == "ACCEPTED"


def anomaly(row):
    """Why a result needs an examination, or None."""
    if row["observed"] == FAILURE:
        return "the driver gave no verdict"
    if row["observed"] in DECIDED:
        if row["observed"] != row["expected"]:
            if {row["observed"], row["expected"]} == {PROVED, LICENSED}:
                return "the probe and the answer do not agree about the use of a fast-math flag"
            if row["observed"] in (PROVED, LICENSED):
                return "a wrong rewrite was proved"
            return "an identity was refuted" if row["expected"] in (PROVED, LICENSED) else "a counterexample depends on a value that is not known"
        if row["replay"] == "NOT_FINISHED":
            return "the replay of the evidence did not finish"
        if row["replay"] != "ACCEPTED":
            return "replay did not accept the evidence"
        if row["scope"] not in ("Rewrite", "Function"):
            return "the claim is not about the complete rewrite or function"
    return None


def state(rows):
    """The state of one opcode on one path, with its types and reasons. `rows` has the results of its probes."""
    types = {}
    for row in rows:
        types.setdefault(row["types"], {})[row["kind"]] = row
    done = {name: [] for name in STATES}
    reasons = []
    for ty, kinds in types.items():
        if "pattern" in kinds:
            if accepted(kinds["pattern"], PROVED):
                done["pattern only"].append(ty)
            continue
        first, mutant = kinds["identity"], kinds.get("mutant")
        if accepted(first, PROVED) and "preservation" in first:
            done["preservation only"].append(ty)
            continue
        if accepted(first, LICENSED):
            done["licensed"].append(ty)
            continue
        if accepted(first, PROVED):
            full, partial = ("sequential model", "sequential proof only") if "sequential" in first else ("supported", "proof only")
            done[full if mutant is None or accepted(mutant, REFUTED) else partial].append(ty)
            continue
        done["unresolved" if first["observed"] in (UNKNOWN, TIMEOUT) else "unsupported"].append(ty)
        reasons.append(dict(types=ty, observed=first["observed"], reason=first.get("reason", "the result is not as expected")))
    found = dict(state=next((name for name in STATES if done[name]), "unsupported"))
    found["types"] = {name: tys for name, tys in done.items() if tys}
    if reasons:
        found["reasons"] = reasons
    return found


def summary(opcodes):
    """Category to path to the number of opcodes in each state."""
    table = {}
    for row in opcodes.values():
        for path in PATHS:
            table.setdefault(row["category"], {}).setdefault(path, Counter())[row[path]["state"]] += 1
    return {name: {path: dict(counts) for path, counts in paths.items()} for name, paths in table.items()}


def provenance():
    """The inputs of this measurement. `compare` ignores this field."""
    pin = re.search(r"^pin=([0-9a-f]{40})$", (ROOT / "mir-infra/bootstrap.sh").read_text(), re.M)
    commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True)
    return dict(llvm=pin[1] if pin else None, commit=commit.stdout.strip() or None)


def plan(only="", paths=PATHS):
    """The opcodes and one row for each probe and path. A row has no result here."""
    names = (ROOT / "integration/opcodes.txt").read_text().split()
    category = probes.category()
    if set(category) != set(names):
        sys.exit(f"probes.py and integration/opcodes.txt are different: {sorted(set(category) ^ set(names))}")
    made = probes.build(lambda name: (ROOT / "examples" / f"{name}.mir").read_text())
    wanted = [n for n in names if re.search(only, n)]
    for path in PATHS:
        if missing := set(names) - {p.opcode for p in made if path in p.paths}:
            sys.exit(f"no probe on the {path} path: {sorted(missing)}")
    rows = []
    for k, probe in enumerate(made):
        for path in probe.paths:
            if probe.opcode in wanted and path in paths:
                rows.append(dict(opcode=probe.opcode, path=path, types=probe.types, kind="pattern" if probe.pattern else "identity",
                                 expected=LICENSED if probe.licence else PROVED, probe=probe, wrong=False, name=f"p{k:04}i"))
    keys = Counter(label(r) for r in rows)
    if double := [k for k, n in keys.items() if n > 1]:
        sys.exit(f"two probes have the same label: {double}")
    return wanted, category, rows


def label(row):
    return row["opcode"], row["path"], row["types"]


def partition(rows, total):
    """A round robin over the shards for each path. The mutant of a probe runs in the shard of the probe."""
    lanes = [[r for r in rows if r["path"] == path] for path in PATHS]
    return [[r for lane in lanes for r in lane[k::total]] for k in range(total)]


def uncovered(rows, parts):
    """Why the parts do not have each probe exactly one time, or None. An empty part is a shard without work."""
    if sorted(label(r) for part in parts for r in part) != sorted(map(label, rows)):
        return "the parts and the probe list are different"
    if not all(parts):
        return f"part {[bool(part) for part in parts].index(False)} is empty"
    return None


def shard(text):
    """`2/8` is the third of eight shards."""
    found = re.fullmatch(r"(\d+)/(\d+)", text)
    if not found or int(found[1]) >= int(found[2]):
        raise argparse.ArgumentTypeError("expected NUMBER/TOTAL with a number from 0 to TOTAL-1")
    return int(found[1]), int(found[2])


def selected(rows, part):
    """The rows of one shard, after a check of all shards."""
    number, total = part
    parts = partition(rows, total)
    if why := uncovered(rows, parts):
        sys.exit(why)
    return parts[number]


def listed(args):
    for row in selected(plan()[2], args.shard):
        print(*label(row), sep=" / ")
    return 0


def run(args):
    if args.shard and (args.only or list(args.paths) != list(PATHS) or args.markdown):
        sys.exit("--shard is a part of the complete table: it permits no --only, --paths or --markdown")
    if not args.gmir.is_file():
        sys.exit(f"{args.gmir} is not there. Run `lake build` and mir-infra/build.sh first.")
    wanted, category, rows = plan(args.only, args.paths)
    if args.shard:
        rows = selected(rows, args.shard)
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="opcode-support-") as work:
        runner = Runner(args.gmir.resolve(), Path(work), args.jobs, args.batch, sys.stderr)
        for path in args.paths:
            part = [r for r in rows if r["path"] == path]
            if part:
                runner.measure(part, path)
            # A mutant can show something only if the driver accepts the form.
            wrong = [dict(opcode=r["opcode"], path=path, types=r["types"], kind="mutant",
                          expected=UNKNOWN if "preservation" in r else REFUTED, probe=r["probe"], wrong=True,
                          name=r["name"][:-1] + "m") for r in part if r["observed"] in (PROVED, LICENSED) and r["probe"].mutant]
            if wrong:
                runner.measure(wrong, path)
            rows += wrong
        print(f"{runner.count} gmir processes, {time.monotonic() - start:.0f} s", file=sys.stderr)
    rows = [{k: v for k, v in r.items() if k not in ("probe", "wrong")} for r in rows]
    if args.shard:
        # The table and its anomalies come from `join`.
        part = dict(format=PART, shard=args.shard, provenance=provenance(), engines=runner.engines, results=rows)
        args.json.write_text(json.dumps(part, indent=1, sort_keys=True) + "\n")
        print(f"shard {args.shard[0]} of {args.shard[1]}: {len(rows)} results")
        return 0
    return write(args, rows, runner.engines, provenance(), wanted, category)


def write(args, rows, engines, source, wanted, category):
    """Write the table of the measured rows. The exit code is 1 if there are anomalies."""
    order = {n: k for k, n in enumerate(wanted)}
    rows = sorted(rows, key=lambda r: (order[r["opcode"]], PATHS.index(r["path"]), r["name"]))
    results = [{k: v for k, v in r.items() if k != "name"} | dict(engine=engines.get(r["path"])) for r in rows]
    paths = [p for p in PATHS if p in getattr(args, "paths", PATHS)]
    opcodes = {}
    for name in wanted:
        opcodes[name] = dict(category=category[name])
        for path in paths:
            opcodes[name][path] = state([r for r in results if r["opcode"] == name and r["path"] == path])
    doc = dict(format=FORMAT, provenance=source, opcodes=opcodes, results=results,
               anomalies=[dict(r, anomaly=why) for r in results if (why := anomaly(r))])
    if set(paths) == set(PATHS):
        doc["summary"] = summary(opcodes)
    args.json.write_text(json.dumps(doc, indent=1, sort_keys=True) + "\n")
    if args.markdown and "summary" in doc:
        args.markdown.write_text(markdown(doc))
    return report(doc)


def join(args):
    """Make the complete table from the files of all shards. Each probe must have exactly one result."""
    wanted, category, rows = plan()
    parts = [json.loads(path.read_text()) for path in args.sources]
    if any(part.get("format") != PART for part in parts):
        sys.exit(f"a file does not have the format {PART}")
    total = parts[0]["shard"][1]
    if sorted(part["shard"] for part in parts) != [[k, total] for k in range(total)]:
        sys.exit(f"expected each of the {total} shards one time, found {sorted(part['shard'] for part in parts)}")
    if any(part["provenance"] != parts[0]["provenance"] for part in parts):
        sys.exit("the shards are from different commits")
    parts.sort(key=lambda part: part["shard"])
    first = [[r for r in part["results"] if r["kind"] != "mutant"] for part in parts]
    if why := uncovered(rows, first):
        sys.exit(why)
    for part, probed in zip(parts, first, strict=True):
        mutants = [label(r) for r in part["results"] if r["kind"] == "mutant"]
        if len(mutants) != len(set(mutants)) or not set(mutants) <= set(map(label, probed)):
            sys.exit(f"shard {part['shard'][0]}: a mutant is not of one probe of the shard")
    engines = {}
    for part in parts:
        for path, engine in part["engines"].items():
            if engines.setdefault(path, engine) != engine:
                sys.exit(f"the shards have different engines on the {path} path")
    return write(args, [r for part in parts for r in part["results"]], engines, parts[0]["provenance"], wanted, category)


def report(doc):
    """Print the anomalies. The exit code is 1 if there are any."""
    for row in doc["anomalies"]:
        print("anomaly:", json.dumps(row, sort_keys=True))
    print(len(doc["results"]), "results,", len(doc["anomalies"]), "anomalies")
    return bool(doc["anomalies"])


def cell(text):
    return text.replace("|", "\\|").replace("<", "&lt;").replace(">", "&gt;").replace("\n", " ")


def described(entry):
    """The types and the reasons of one path as the text of a table cell."""
    parts = []
    for name, types in entry["types"].items():
        if name in ("supported", "sequential model", "proof only", "sequential proof only", "licensed", "preservation only",
                    "pattern only"):
            parts.append(("" if name == "supported" else name + ": ") + "; ".join(types))
    grouped = {}
    for row in entry.get("reasons", ()):
        text = row["reason"] if row["observed"] == "UNSUPPORTED" else f"{row['observed']}: {row['reason']}"
        grouped.setdefault(text, []).append(row["types"])
    usable = bool(parts)
    for text, types in grouped.items():
        parts.append((f"not {'; '.join(types)}: " if usable or len(grouped) > 1 else "") + text)
    return "<br>".join(cell(p) for p in parts) or "-"


def markdown(doc):
    names = list(STATES)
    lines = ["# Support for each generic opcode", "",
             "This table is generated. Do not edit it. `mir-infra/support/matrix.py` makes it from the answers of the public `gmir` executable,",
             "and CI makes it again for each push to main. [opcode-matrix.json](opcode-matrix.json) has each result.", "",
             "- **Rewrite path**: `gmir verify FILE`, for a standalone rewrite. A result of its second path, which compares two functions, counts also.",
             "- **Function path**: `gmir diff BEFORE AFTER --forward`, for a pair of complete MIR functions.", "",
             "Each opcode has probes at a few fixed types. A state is a statement about these probes and not about each type, flag or context.",
             "The function probes use the `amdgcn-amd-amdhsa` target with `gfx1250`. The types use the names of LLVM: `i32` is the integer LLT",
             "that older MIR files write as `s32`.", "", "| State | Meaning |", "| --- | --- |"]
    lines += [f"| {name} | {text} |" for name, text in STATES.items()]
    lines += ["", "## Summary", "", "| Category | Opcodes | Path | " + " | ".join(names) + " |", "| --- | ---: | --- |" + " ---: |" * len(names)]
    total = {path: Counter() for path in PATHS}
    for name in sorted(doc["summary"]):
        for path in PATHS:
            counts = Counter(doc["summary"][name][path])
            total[path] += counts
            lines.append(f"| {name} | {counts.total()} | {path} | " + " | ".join(str(counts[s]) for s in names) + " |")
    for path in PATHS:
        lines.append(f"| **All** | {total[path].total()} | {path} | " + " | ".join(str(total[path][s]) for s in names) + " |")
    lines += ["", "## Opcodes", "",
              "The columns `types` give the types with support, and then the reason of the driver for each form without support.", "",
              "| Opcode | Category | Rewrite path | Rewrite types and reasons | Function path | Function types and reasons |",
              "| --- | --- | --- | --- | --- | --- |"]
    for name, row in sorted(doc["opcodes"].items()):
        lines.append(f"| `{name}` | {row['category']} | " + " | ".join(f"{row[p]['state']} | {described(row[p])}" for p in PATHS) + " |")
    return "\n".join(lines) + "\n"


def load(path):
    doc = json.loads(path.read_text())
    if doc.get("format") != FORMAT:
        sys.exit(f"{path}: the format is not {FORMAT}")
    return doc


def compare(args):
    """Fail if the two measurements are different. The provenance is not compared."""
    old, new = ({k: v for k, v in load(p).items() if k != "provenance"} for p in (args.old, args.new))
    if old == new:
        print("the two tables are equal")
        return 0
    before, after = ({(r["opcode"], r["path"], r["types"], r["kind"]): r for r in doc["results"]} for doc in (old, new))
    for key in sorted(before.keys() | after.keys()):
        if before.get(key) != after.get(key):
            print(*key, sep=" / ")
            print("  old:", json.dumps(before.get(key), sort_keys=True))
            print("  new:", json.dumps(after.get(key), sort_keys=True))
    print("the two tables are different")
    return 1


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    p = commands.add_parser("run", help="measure the product and write the table")
    p.add_argument("--json", type=Path, required=True)
    p.add_argument("--markdown", type=Path)
    p.add_argument("--gmir", type=Path, default=ROOT / ".lake/build/bin/gmir")
    p.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1),
                   help="gmir processes at the same time. Each can need 4 GB")
    p.add_argument("--batch", type=int, default=BATCH, help="probes in one process")
    p.add_argument("--only", default="", help="a regular expression for the opcode names. The table is then not complete")
    p.add_argument("--paths", nargs="+", choices=PATHS, default=PATHS)
    p.add_argument("--shard", type=shard, metavar="N/TOTAL", help="measure one part of the probes. `join` makes the table")
    p.set_defaults(action=run)
    p = commands.add_parser("list", help="print the probes of one shard. It starts no gmir process")
    p.add_argument("--shard", type=shard, metavar="N/TOTAL", default=(0, 1))
    p.set_defaults(action=listed)
    p = commands.add_parser("join", help="write the table from the files of all shards")
    p.add_argument("sources", type=Path, nargs="+")
    p.add_argument("--json", type=Path, required=True)
    p.add_argument("--markdown", type=Path)
    p.set_defaults(action=join)
    p = commands.add_parser("render", help="write the Markdown table of a JSON file")
    p.add_argument("source", type=Path)
    p.add_argument("--markdown", type=Path, required=True)
    p.set_defaults(action=lambda a: a.markdown.write_text(markdown(load(a.source))) and 0)
    p = commands.add_parser("compare", help="fail if two JSON files have different results")
    p.add_argument("old", type=Path)
    p.add_argument("new", type=Path)
    p.set_defaults(action=compare)
    p = commands.add_parser("anomalies", help="fail if a JSON file has anomalies")
    p.add_argument("source", type=Path)
    p.set_defaults(action=lambda a: report(load(a.source)))
    args = parser.parse_args()
    sys.exit(args.action(args))


if __name__ == "__main__":
    main()
