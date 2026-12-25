# Reproduce the Pre-ISel verification release report

## Assemble the release ledger

Run from the repository root. [Stage A](coverage.json) is a byte-pinned input
to every benchmark. [H](results-H.json) binds its SHA-256 to the separately
measured results and to both derived tables. This command produces the completed
`coverage.json` in the build directory. Only the stage states and measurement
replace placeholders. The full H evidence index is under `releaseReview`.

```bash
python3.13 -B -S - <<'PY'
from hashlib import sha256
import json
from pathlib import Path

docs = Path("docs/pre-isel")
h = json.loads((docs / "results-H.json").read_bytes())
for name, digest in {h["inventory"]: h["inventorySHA256"], **h["derivedSHA256"]}.items():
    assert sha256((docs / name).read_bytes()).hexdigest() == digest
a = json.loads((docs / h["inventory"]).read_bytes())
assert a["stages"].keys() == h["stages"].keys()
assert a["assignmentSHA256"] == h["assignmentSHA256"]
assert a["contract"] == h["contract"]
assert a["stageBase"] == h["baselines"]["frozen"]["revision"]
assert a["product"] == h["baselines"]["frozen"]["product"]
for run in h["measurement"].values():
    for pop, counts in a["denominators"].items():
        measured = run["populations"][pop]
        for name, n in counts["groups"].items():
            assert sum(measured["groups"][name].values()) == n
        for name in ["unfiltered", *a["targetPercent"]]:
            assert measured[name]["denominator"] == counts[name]
out = Path(".build/phase25/H/coverage.json")
out.parent.mkdir(parents=True, exist_ok=True)
a.update(stages=h["stages"], measurement=h["measurement"]["postClose"]["artifact"], releaseReview=h)
out.write_text(json.dumps(a, indent=2) + "\n")
PY
```

## Reading the tables

* [functions-H.tsv](functions-H.tsv) has one line per frozen ID in Stage A order.
  `archive` is the earlier corpus5 status where available. `expected` is the frozen
  obligation when specified. `postG` and `postClose` are the measured verdicts.
  `contract` compares the two nonempty hashes or says `unpaired` when either is missing.
  All other result fields describe post-Close. A dash denotes no field.
  Only the first FP diagnostic is shown before repeated unresolved sites.
  The artifact keeps the entire `firstBlocker`, `exactFPCause`, assumptions and evidence path.
* [metrics-H.tsv](metrics-H.tsv) labels the two measured revisions G and Close.
  Select the same population, axis, key and set for both. `n` is the set size.
  `percent` is 100 times decisions divided by n for changed sets. `unfiltered`
  gives the matching decision count and denominator before filtering.
  An absent filter has zero members and no rate. A dash denotes an undefined statistic.
  Columns for all three cache measures are CI pending for every key. No hit counter,
  cold run or warm run is present. A disabled proof cache gives no reuse estimate.
* A whole comparison contributes once to each distinct family, target opcode or LLT
  on either side. Pass lists stay intact. [Family resolution](diagnosis.py)
  uses the H trunk registry for both runs and preserves the printed IDs of unknown
  intrinsics. `type` includes exact scalar, pointer and vector spellings.
  `shape` distinguishes presence of vector types. These are overlapping
  views of the frozen classifications, with no format inference or causal attribution.
  `phase27` and `phase28` are additional whole-registry summaries.
* Under `all`, separate rows show unchanged, invalid and noncomparable populations.
  `common` and `new` select the same IDs in both runs by whether both runs decided
  them or only post-Close did. These sets have no independent coverage target.
  The [benchmark](benchmark.py) records per-process GNU time wall milliseconds
  and peak RSS in KiB. `verify` covers diff, `replay` includes all replay attempts
  and `claimReplay` takes only strict replays of function claims. Rejections on
  nonclaims are counted in `replayRejected`. No row is skipped and neither table
  contains a tool error. Times include startup and cannot be added across overlapping keys.

## Regenerate the two tables

Use Python 3.13 from the checkout containing this report.
Set `ARTIFACTS` to the parent of the unpacked `pre-isel-51797979425-1` and
`pre-isel-51815135920-1` directories. Each contains `summary.json` and
`functions.jsonl`. The following reads those CI results without starting the product.
It verifies both pairs of hashes, rebuilds the expected ordered-access metadata,
checks frozen fields and replay outcomes, and reproduces the aggregates.
For independent proof replay use the [raw CI inputs](limitations.md#reproduce-a-row).

```bash
set -eu
out=.build/phase25/H
python3.13 -B -S - "$ARTIFACTS" "$out" <<'PY'
from collections import Counter, defaultdict
from pathlib import Path
from statistics import median
import csv, json, sys

sys.path.insert(0, "docs/pre-isel")
import preisel as p
import benchmark as b
import diagnosis
from docs.phase27 import workloads as integer
from docs.phase28 import workloads as memory

root, out = map(Path, sys.argv[1:])
out.mkdir(parents=True, exist_ok=True)
record = json.loads((p.HERE / "results-H.json").read_bytes())
assert p.sha((p.HERE / "coverage.json").read_bytes()) == record["inventorySHA256"]
ledger, frozen = p.load()
history = {(x["file"], x["name"]): x["status"] for x in p.unpack(p.HERE / "history.json.xz")["measurements"]}
tables = []
for label in ("postG", "postClose"):
    run = record["measurement"][label]
    folder = root / run["artifact"]
    for name, digest in run["sha256"].items():
        assert p.sha((folder / name).read_bytes()) == digest
    summary = json.loads((folder / "summary.json").read_bytes())
    assert summary["identity"] == run["identity"] and not summary["retainedRegressions"]
    with (folder / "functions.jsonl").open() as stream:
        rows = [json.loads(line) for line in stream]
    changes = []
    for k, (r, src) in enumerate(zip(rows, frozen, strict=True)):
        expected = src.copy()
        if label == "postClose":
            for side in p.SIDES:
                expected[side] = diagnosis.ordered_accesses(src[side])
                if expected[side] != src[side]:
                    changes.append((k, side))
        assert all(r[key] == value for key, value in expected.items()), k
        assert not r.get("expectationError") and r["verdict"] != "TOOL_ERROR"
        if r["verdict"] in b.DECISIONS:
            assert (r["scope"], r["direction"], r["exit"]) == ("Function", "new_refines_old", 0)
            assert (r["replay"], r["replayExit"]) == ("ACCEPTED", 0) and r["contractHash"]
            assert r.get("expected") in (None, r["verdict"])
        else:
            assert r["firstBlocker"]
        assert ledger["retained"].get(r["id"], r["verdict"]) == r["verdict"]
    assert b.summarize(rows, ledger["denominators"]) == summary["populations"]
    assert b.package_c(rows) == summary["packageC"] and summary["packageC"]["state"] == "PASS"
    tables.append(rows)
assert changes == [(k, side) for k in range(3920, 3928) for side in p.SIDES]
before, after = tables

workloads = {"phase27": integer.SETS["amdgpu-legalizer"][2]["legalizer"],
             "phase28": {x["name"] for x in memory.registry()}}
groups = defaultdict(list)
with (out / "functions-H.tsv").open("w") as stream:
    writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
    writer.writerow(["K", "id", "group", "archive", "expected", "postG", "postClose", "scope",
                     "contract", "replay", "cause", "firstBlocker"])
    for k, (x, y) in enumerate(zip(before, after, strict=True)):
        pop = y["population"]
        archived = history[y["origin"], y["function"]] if pop == "history" else "-"
        contract = ("same" if x["contractHash"] == y["contractHash"] else "different") if (
            x["contractHash"] and y["contractHash"]) else "unpaired"
        reason = (y["firstBlocker"] or "-").partition(", unresolved FP")[0]
        writer.writerow([k, y["id"], y["group"], archived, y.get("expected") or "-", x["verdict"],
                         y["verdict"], y["scope"] or "-", contract, y["replay"],
                         y.get("undecidedCause", "-"), reason])
        populations = [pop]
        if pop in ledger["primary"]:
            populations.append("gfx1250")
        if pop == "llvm" and y["stage"] == "legalizer":
            populations.extend(name for name, files in workloads.items() if y["origin"] in files)
        sides = [y[s] for s in p.SIDES]
        keys = {"pass": {y["stage"]}, "all": {"total"},
                "family": {diagnosis.family_key(i) for s in sides for i in s["instructions"]},
                "type": {t for s in sides for t in s["scalarTypes"] + s["vectorTypes"]},
                "shape": {"vector present" if any(s["vectorTypes"] for s in sides) else "no vector"}}
        targets = {i["opcode"] for s in sides for i in s["instructions"] if i["opcode"].startswith("G_AMDGPU_")}
        if targets:
            keys["target opcode"] = targets
        for name in populations:
            for axis, values in keys.items():
                if name in workloads and axis != "all":
                    continue
                for key in values or {"(none)"}:
                    groups[name, axis, key].append(k)

def cost(rows, cmd):
    ms = sorted(r[cmd + "Ms"] for r in rows)
    if not ms:
        return ["-"] * 4
    return [sum(ms), median(ms), ms[(95 * len(ms) - 1) // 100], max(r[cmd + "PeakKiB"] for r in rows)]

statuses = [*b.DECISIONS, "UNKNOWN", "UNSUPPORTED", "INVALID_INPUT", "REGIONS_PROVED",
            "REGIONS_REFUTED", "NO_GMIR_CHANGE", "NO_COMPARABLE_GMIR"]
with (out / "metrics-H.tsv").open("w") as stream:
    writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
    writer.writerow(["population", "by", "key", "set", "run", "n", "decisions", "percent", "unfiltered",
                     *statuses, "replayRejected", *(cmd + field for cmd in ("verify", "replay", "claimReplay")
                     for field in ("SumMs", "MedianMs", "P95Ms", "PeakKiB")),
                     "coldCache", "warmCache", "proofReuseRate"])
    for key, indices in sorted(groups.items()):
        changed = [i for i in indices if after[i]["group"] == "changed"]
        sets = {"unfiltered": changed, **{s: [i for i in changed if s in after[i]["scopes"]] for s in p.SCOPES}}
        if key[1] == "all":
            sets.update({s: [i for i in indices if after[i]["group"] == s] for s in p.GROUPS if s != "changed"})
            sets["new"] = [i for i in changed if before[i]["verdict"] not in b.DECISIONS
                           and after[i]["verdict"] in b.DECISIONS]
            sets["common"] = [i for i in changed if before[i]["verdict"] in b.DECISIONS
                              and after[i]["verdict"] in b.DECISIONS]
        for label, rows in zip(("G", "Close"), tables):
            total = sum(rows[i]["verdict"] in b.DECISIONS for i in changed)
            for subset, members in sets.items():
                if not members and subset != "unfiltered":
                    continue
                part = [rows[i] for i in members]
                claims = [r for r in part if r["verdict"] in b.DECISIONS]
                counts = Counter(r["verdict"] for r in part)
                assert not counts.keys() - set(statuses)
                rate = (f"{100 * len(claims) / len(part):.2f}" if part and subset in ("unfiltered", *p.SCOPES)
                        else "-")
                writer.writerow([*key, subset, label, len(part), len(claims), rate, f"{total}/{len(changed)}",
                                 *(counts[s] for s in statuses), sum(r["replayExit"] != 0 for r in part),
                                 *cost(part, "verify"), *cost(part, "replay"), *cost(claims, "replay"),
                                 "CI pending", "CI pending", "CI pending"])
PY
cmp docs/pre-isel/metrics-H.tsv "$out/metrics-H.tsv"
cmp docs/pre-isel/functions-H.tsv "$out/functions-H.tsv"
```
