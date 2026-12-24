#!/usr/bin/env python3
"""Compare the acceptance record and the ledger of Phase 2.8 with the output of a run. It starts no product command and writes nothing.

    python3 docs/phase28/record.py run RECORD --corpus DIR --corpus-table FILE --perf-table FILE --workloads DIR
    python3 docs/phase28/record.py ledger LOGS

`run` compares numbers. RECORD is docs/phase28/acceptance.md. DIR of --corpus is the output of `measure.py corpus` for the new revision, and the two
tables are the output of `report.py corpus` and `report.py perf`. DIR of --workloads is the directory of workloads.py.

Equal in both: the checker digest, each count of a verdict, each class of a changed verdict, and the number of claims with each
condition. A time is never equal in two runs, and it depends on the other jobs of the host. So the performance must have the same
workloads with a claim or an accepted replay on both sides, and no ratio of the CPU times above LIMIT. A ratio that differs
from the record by more than TOLERANCE is a note and no difference.

`ledger` reads the ledger (key `memory` of docs/phase26/coverage.json) and the logs of the complete matrix (tests/matrix.py) below
LOGS. Each test that a subcase cites must have a result `ok` in a log without a failure. A skipped test is no evidence. If a
subcase cites a class or a module, one test must have passed, and each test that was not skipped.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

CLAIMS = ("PROVED", "REFUTED")
TOLERANCE, LIMIT = 0.15, 1.5
# A row of the history in the record, and the row of `report.py corpus`.
HISTORY = {
    "Functions": "Total functions discovered",
    "Functions with GMIR changes": "Functions with GMIR changes",
    "Function-level `PROVED`": "Function-level PROVED",
    "Function-level `REFUTED`": "Function-level REFUTED",
    "Local results only": "Local-only results (REGIONS_*, SLICE_*)",
    "`UNKNOWN`": "UNKNOWN",
    "`UNSUPPORTED`": "UNSUPPORTED",
    "Capture failures": "UNSUPPORTED: capture failures",
    "Strict replays that failed": "Replay failures",
    "Outputs without a claim and without evidence to replay": "Outputs without a claim and without evidence to replay"}
WORKLOADS = {
    "Small rewrite": "small", "Arithmetic with flags": "flags", "Choices": "choices", "Two results": "results", "Bit fields": "bits",
    "Several blocks": "blocks", "Loop (`count_mask`)": "loop", "512 instructions": "large",
    "Local change, empty cache": "incremental-cold", "Local change, warm cache": "incremental-warm",
    "Strict replay: small rewrite": "small-replay", "Strict replay: flags": "flags-replay", "Strict replay: choices": "choices-replay",
    "Strict replay: two results": "results-replay", "Strict replay: bit fields": "bits-replay",
    "Strict replay: several blocks": "blocks-replay", "Strict replay: loop": "loop-replay",
    "Strict replay: 512 instructions": "large-replay"}


def tables(text):
    """Each Markdown table as a list of rows. The first row is the head."""
    found, rows = [], []
    for line in [*text.splitlines(), ""]:
        if line.startswith("|"):
            cells = [x.strip() for x in line.strip().strip("|").split("|")]
            if not all(re.fullmatch(r":?-+:?", x) for x in cells):
                rows.append(cells)
        elif rows:
            found.append(rows)
            rows = []
    return found


def section(text, title):
    parts = re.split(r"(?m)^(?=#{2,3} )", text)
    found = [p for p in parts if p.startswith((f"## {title}\n", f"### {title}\n"))]
    if len(found) != 1:
        raise SystemExit(f"the record has {len(found)} sections with the title {title}")
    return found[0]


def conditions(reports):
    """(claims, claims with each condition) of the report rows of a run."""
    count, total = Counter(), 0
    for path in reports:
        for row in (json.loads(path.read_text()).get("functions") or {}).values():
            if row["status"] in CLAIMS:
                total += 1
                count.update({x.partition(":")[0] if x.startswith(("memory-interference", "memory-bytes")) else x
                              for x in row.get("assumptions") or ()})
    return total, count


def check_claims(pairs):
    """Compare every function claim with the accepted strict replay of its own output."""
    for path, log in pairs:
        rows = json.loads(path.read_text()).get("functions")
        if not rows:
            yield f"{path}: expected a function comparison"
            continue
        claims = {n: x for n, x in rows.items() if x["status"] in CLAIMS}
        if not claims:
            continue
        if not log.is_file() or not (text := log.read_text().strip()):
            yield f"{path}: missing strict replay"
            continue
        answer = json.loads(text)
        accepted = {Path(m["evidence"]).name.split("-", 1)[1]: m for m in answer.get("manifests", [])
                    if m["status"] == answer["status"] == "ACCEPTED"}
        for n, x in claims.items():
            m = accepted.get(n, {})
            f = m.get("function") or {}
            if (m.get("claim", {}).get("status") != x["status"] or f.get("status") != x["status"]
                    or not f.get("theorem") or f["theorem"] != x["function"]["theorem"]
                    or f.get("assumptions") != x.get("assumptions")):
                yield f"{path}/{n}: no matching strict replay"


def compare(record, corpus, corpus_table, perf_table, workloads):
    """(differences, notes)."""
    bad, notes = [], []

    def same(what, want, got):
        if want != got:
            bad.append(f"{what}: the record has {want}, and the run has {got}")

    digest = re.search(r"\| Checker digest \| `([0-9a-f]{64})`", record)
    digests = {json.loads(p.read_text()).get("checkerDeps") for d in (corpus, workloads / "out") for p in d.rglob("manifest.json")}
    same("checker digest", {digest and digest[1]}, digests)

    history, changes = tables(section(record, "Historical verdicts"))[:2]
    metric, moved = tables(corpus_table)[:2]
    run = {row[0]: row[1:] for row in metric[1:]}
    same("rows of the history", sorted(HISTORY), sorted(r[0] for r in history[1:]))
    for name, *cells in history[1:]:
        same(name, cells, run.get(HISTORY.get(name)))

    # The record puts several changes in one row: `A` or `B` to `C` or `D`.
    got = Counter()
    for old, new, count, kind in moved[1:]:
        got[old, new] += int(count)
    for text, count, _ in changes[1:]:
        old, new = (re.findall(r"`(\w+)`", x) for x in text.split(" to "))
        same(text, int(count), sum(got.pop((a, b), 0) for a in old for b in new))
    same("changes without a row in the record", {}, dict(got))

    legalizer = tables(section(record, "Legalizer workloads"))[0]
    statuses = Counter(x["status"] for p in (workloads / "out").glob("*/out/report.json")
                       for x in json.loads(p.read_text())["functions"].values())
    same("Legalizer counts", {k.strip("`"): int(n) for k, n in legalizer[1:]}, dict(statuses))

    sides = (conditions(corpus.glob("*/report.json")), conditions((workloads / "out").glob("*/out/report.json")))
    listed = set()
    for name, *cells in tables(section(record, "Claims with a condition"))[0][1:]:
        key = re.findall(r"`([^`]+)`", name)
        keys = key or ["memory-interference", "memory-bytes"]
        listed |= set(keys)
        for k in keys:
            for side, cell, (total, count) in zip(("corpus", "workloads"), cells, sides, strict=True):
                numbers = [int(x) for x in re.findall(r"\d+", cell)]
                same(f"{k} ({side})", numbers, [count[k], total][:max(1, len(numbers))])
    other = {k for _, count in sides for k in count} - listed
    same("conditions without a row in the record", set(), other)

    performance, additional = tables(section(record, "Performance"))
    column = performance[0].index("CPU ratio")
    rows = tables(perf_table)[0][1:]
    # The two additional P0 inputs had no function theorem at the phase baseline.
    extra = {"facts", "vectors", "facts-replay", "vectors-replay"}
    same("additional performance workloads", sorted(extra), sorted(r[0] for r in additional[1:]))
    same("additional results", {r[0]: r[-2:] for r in additional[1:]}, {r[0]: r[-2:] for r in rows if r[0] in extra})
    rows = [r for r in rows if r[0] not in extra]
    ratios = {r[0]: float(r[-5]) for r in rows}
    same("rows of the performance", sorted(WORKLOADS), sorted(r[0] for r in performance[1:]))
    same("workloads of the performance", sorted(WORKLOADS.values()), sorted(ratios))
    for r in rows:
        if not all(re.fullmatch(r"\{PROVED: \d+\}|ACCEPTED", x) for x in r[-2:]) or r[-1] != r[-2]:
            bad.append(f"{r[0]}: the results are {r[-2]} and {r[-1]}")
    for r in performance[1:]:
        name = WORKLOADS.get(r[0])
        if name in ratios and (ratios[name] > LIMIT or abs(float(r[column]) - ratios[name]) > TOLERANCE):
            (bad if ratios[name] > LIMIT else notes).append(f"{r[0]}: the CPU ratio is {ratios[name]}, and the record has {r[column]}")
    kept = [float(r[column]) for r in performance[1:]]
    claim = re.search(r"between (\d\.\d\d) and (\d\.\d\d) times", record)
    same("range of the CPU ratios", claim and [float(x) for x in claim.groups()], [min(kept), max(kept)])
    return bad, notes


def workload_delta(saved, current):
    """Check the historical Phase 2.8 D-to-Release counts on the indexed functions."""
    import workloads

    delta = Counter((d["old"], d["new"]) for d in workloads.changes(saved, current))
    expected = {("UNSUPPORTED", "UNKNOWN"): 31, ("REGIONS_REFUTED", "UNSUPPORTED"): 4, ("UNKNOWN", "REFUTED"): 3}
    count, scope = 0, Counter()
    for name, file in json.loads((current / "index.json").read_text())["files"].items():
        for part in file["parts"]:
            prefix = part["name"]
            sides = [workloads.functions((current / "captures" / name / f"{prefix}.{k}.mir").read_text())[1]
                     for k in ("before", "after")]
            rows = json.loads((current / "out" / prefix / "out/report.json").read_text())["functions"]
            for n, row in rows.items():
                if row["status"] in ("NO_GMIR_CHANGE", "NO_COMPARABLE_GMIR"):
                    continue
                count += 1
                if not any(workloads.outside(s[n]) for s in sides):
                    scope[row["status"]] += 1
    if delta != expected or sum(delta.values()) != 38 or count != 409 or scope != {"PROVED": 62}:
        raise ValueError((delta, count, scope))
    print("Phase 2.8 D to Release", delta, count, scope)


def results(logs):
    """{(module, class, test): "ok", or another end} of the unittest logs, and the names of the Lean files with a log."""
    found, lean = {}, set()
    for path in sorted(logs.rglob("*.log")):
        text = path.read_text(errors="replace")
        if m := re.fullmatch(r"g\d\d-lean-([\w-]+)", path.stem):
            lean.add(m[1])
        passed = re.search(r"(?m)^Ran \d+ tests? in .*\n\nOK\b", text)
        # A test can print between its name and its result, so a part ends at the name of the next test.
        parts = re.split(r"(?m)^(?=\w+ \([\w.]+\)(?:\n| \.\.\. ))", text)
        for part in parts:
            if m := re.match(r"(\w+) \((\w+)\.(\w+)\.\1\)", part):
                end = "skipped" if re.search(r"(?m)(?:\.\.\. |^)skipped ", part) else "ok" if passed else "in a log without OK"
                if found.setdefault((m[2], m[3], m[1]), end) == "ok":
                    found[m[2], m[3], m[1]] = end
    return found, lean


def ledger(memory, logs):
    """The faults of the ledger, and the number of the cited tests that passed."""
    found, lean = results(logs)
    bad, passed = [], set()
    for item in memory["acceptance"].values():
        for s in item["subcases"]:
            if s["status"] == "VERSION-INAPPLICABLE":
                continue
            if s["status"] != "PASS" or not s["evidence"]:
                bad.append(f"{s['id']}: {s['status']}, {len(s['evidence'])} citations")
            for cited in s["evidence"]:
                path, _, name = cited.partition(":")
                module = Path(path).stem
                if path.startswith("tests/") and path.endswith(".lean"):
                    if module != "Trust" and module not in lean:
                        bad.append(f"{s['id']}: no log of {path}")
                elif path.startswith("tests/test_"):
                    want = tuple([module, *name.split(".")] if name else [module])
                    ends = {k: end for k, end in found.items() if k[:len(want)] == want}
                    # A class or a module can have a skipped test. It is no evidence, and another test must have passed.
                    whole = "ok" in ends.values() and not name.count(".")
                    wrong = sorted({end for end in ends.values() if end != "ok" and not (whole and end == "skipped")})
                    if not ends or wrong:
                        bad.append(f"{s['id']}: {cited}: {', '.join(wrong) or 'no result in the logs'}")
                    passed |= {k for k, end in ends.items() if end == "ok"}
    return bad, len(passed)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="action", required=True)
    p = sub.add_parser("run")
    p.add_argument("record", type=Path)
    for name in ("--corpus", "--corpus-table", "--perf-table", "--workloads"):
        p.add_argument(name, type=Path, required=True)
    sub.add_parser("ledger").add_argument("logs", type=Path)
    args = ap.parse_args()
    if args.action == "ledger":
        memory = json.loads((Path(__file__).resolve().parents[2] / "docs/phase26/coverage.json").read_text())["memory"]
        (bad, count), notes = ledger(memory, args.logs), []
        good = f"each citation of {len(memory['acceptance'])} items has a passed test: {count} tests"
    else:
        bad, notes = compare(args.record.read_text(), args.corpus, args.corpus_table.read_text(), args.perf_table.read_text(), args.workloads)
        bad.extend(check_claims((p, args.corpus / (p.parent.name + ".replay.log")) for p in args.corpus.glob("*/report.json")))
        out = args.workloads / "out"
        bad.extend(check_claims((p, out / (p.parent.parent.name + ".replay") / "stdout") for p in out.glob("*/out/report.json")))
        good = "the record agrees with the run"
    for x in notes:
        print("NOTE", x)
    for x in bad:
        print("FAIL", x, file=sys.stderr)
    print(good if not bad else f"{len(bad)} differences")
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main())
