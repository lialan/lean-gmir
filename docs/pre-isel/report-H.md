# Reproduce the Pre-ISel verification release report

## Assemble the release ledger

Run from the repository root. [Stage A](coverage.json) is a byte-pinned input
to every benchmark. The [H release record](results-H.json) is the completed
ledger for run 51815135920, attempt 1. Its `stageBase`, `product` and `compiler`
preserve Stage A provenance. Use `base` and `baseProduct` for the H trunk
and `measurement.postClose.identity` for the measured commit and CI tools.
The [audit and shard results](limitations.md#measured-workflow) come from
the jobs and gate log of that workflow. The two benchmark tables alone
cannot establish them. The export checks the recorded shard failure against
the regression entry. Candidate requirements stay under `releaseCriteria`.
The [inventory check](../../tests/test_coverage.py) permits one benchmark
inventory in the repository. Export the verified release record under the
artifact name `coverage.json` without overwriting that inventory.
This offline check recomputes the four shortfalls and the
[single-block lower bound](limitations.md#single-block-changes-with-physical-outputs)
from the frozen memberships and the reported function decisions.
It checks all 82 opcode expectations against
both reported outcomes, including the refusal diagnostics and replay levels.
It follows the printed returns in the archived MIR to the target results.
This checks the frozen fixtures, including the six noncomparable controls.
It can reproduce the failed criteria without access to CI. It cannot establish
the missing baseline, check raw proofs or approve a release.

```bash
python3.13 -B -S - <<'PY'
from collections import Counter
from hashlib import sha256
import csv, json, lzma, re, tarfile
from pathlib import Path
from docs.gfx1250 import capture

docs = Path("docs/pre-isel")
raw = (docs / "results-H.json").read_bytes()
h = json.loads(raw)
assert h["inventorySHA256"] == "7a10a2e6425e1c020d96999c5ce18ae2597814d2f40e7e19f3a2472f90700d75"
for name, digest in {h["inventory"]: h["inventorySHA256"], **h["derivedSHA256"]}.items():
    assert sha256((docs / name).read_bytes()).hexdigest() == digest
a = json.loads((docs / h["inventory"]).read_bytes())
for name, digest in a["files"].items():
    assert sha256(Path(name).read_bytes()).hexdigest() == digest
assert a["stages"].keys() == h["stages"].keys()
assert all(h[k] == v for k, v in a.items() if k not in ("stages", "measurement"))
assert a["stageBase"] == h["baselines"]["frozen"]["revision"]
assert a["product"] == h["baselines"]["frozen"]["product"]
close = h["measurement"]["postClose"]
assert close["identity"]["revision"] == h["publication"]["parent"] != h["base"]
assert close["sourceAudit"]["state"] == "PASS" and h["releaseCriteria"]["sourceAudit"] == "BLOCKED"
shards = close["testShards"]
assert set(shards) == {str(i) for i in range(16)}
assert len({s["job"] for s in shards.values()}) == 16
failed_shard = str(h["regression"]["shard"]["index"])
assert shards[failed_shard] == {"job": h["regression"]["job"], "state": "FAIL"}
assert all(s["state"] == "PASS" for i, s in shards.items() if i != failed_shard)
assert close["workflow"] == h["releaseCriteria"]["fullCI"] == "FAIL"
trunk = h["baselines"]["trunk"]
assert trunk == dict(revision=h["base"], product=h["baseProduct"], measurement="CI pending")
for run in h["measurement"].values():
    assert run["identity"]["revision"] != trunk["revision"]
    assert all(run["identity"]["product"][k] != v for k, v in trunk["product"].items())
    assert run["unmeasured"] == dict.fromkeys(
        ("coldCache", "warmCache", "proofReuseRate", "parallelWallTime", "threeIndependentTimings"), "CI pending")
    for pop, counts in a["denominators"].items():
        measured = run["populations"][pop]
        for name, n in counts["groups"].items():
            assert sum(measured["groups"][name].values()) == n
        for name in ["unfiltered", *a["targetPercent"]]:
            assert measured[name]["denominator"] == counts[name]

with lzma.open(a["expectedClassifications"]) as stream:
    frozen = json.load(stream)
with (docs / "functions-H.tsv").open() as stream:
    rows = list(csv.DictReader(stream, delimiter="\t"))

# Isolate the integer observation conflict using only frozen instruction facts.
example = h["primaryObservationLimits"]["flagFreeBitwise"]
bitwise = {"G_AND", "G_OR", "G_XOR"}
allowed = bitwise | {"COPY", "G_MERGE_VALUES", "G_UNMERGE_VALUES", "G_CONCAT_VECTORS"}
selected = {}
for k, src in enumerate(frozen):
    if src["population"] != "llvm" or src["group"] != "changed" or "integer" not in src["scopes"]:
        continue
    sides = (src["before"], src["after"])
    last = sides[0]["instructions"][-1]["opcode"]
    if last in bitwise and all(i["opcode"] in allowed and not i["flags"] for s in sides for i in s["instructions"]):
        assert src["stage"] == "amdgpu-reg-bank-select,amdgpu-reg-bank-legalize"
        assert src["origin"] == "regbankselect-" + last[2:].lower()
        assert all(check["exit"] == 0 for check in src["machineVerifier"])
        assert all(s["blocks"] == {"bb.0": []} and not s["observations"] for s in sides)
        assert all(not i["memory"] and not any(t.startswith("$") for t in i["outputs"])
                   for s in sides for i in s["instructions"])
        selected[k] = last
assert Counter(selected.values()) == example["sourceFinalOpcode"]
assert len({tuple(frozen[k]["inputSHA256"]) for k in selected}) == len(selected) == example["distinctInputPairs"]
for k in selected:
    for fields in (("postG", "postGFirstBlocker", "postGScope", "postGReplay"),
                   ("postClose", "firstBlocker", "scope", "replay")):
        assert tuple(rows[k][f] for f in fields) == ("UNSUPPORTED", "no observable output", "-", "REPLAY_REJECTED")
integer = h["targets"]["integer"]
ceiling = integer["denominator"] - len(selected)
assert ceiling == example["maximumIntegerDecisionsWithTheseRefusals"] < integer["minimumDecisions"]

cases = json.loads(Path(a["opcodeExpectations"]).read_bytes())
duties = {(f"opcode-{group}", c["id"]): c for group in ("cases", "companions") for c in cases[group]}
assert len(duties) == 82
batch = h["expandedOpcodeBatch"]
archive = capture.DOCS / "snapshots.tar.xz"
assert capture.sha(archive.read_bytes()) == cases["archiveSHA256"]
names = {c[side] for c in duties.values() for side in ("before", "after")}
with tarfile.open(archive) as files:
    snapshots = {name: files.extractfile(name + ".mir").read() for name in names}
assert len(set(snapshots.values())) == len(names) == batch["frozenFixtures"]["distinctSnapshots"]
targets = []
failed = set()
primary = []
physical = set()
for k, (src, r) in enumerate(zip(frozen, rows, strict=True)):
    assert (r["K"], r["id"], r["group"]) == (str(k), src["id"], src["group"])
    assert r["filters"] == (",".join(src["scopes"]) or "-")
    decided = r["postClose"] in ("PROVED", "REFUTED")
    if decided:
        assert (r["scope"], r["replay"]) == ("Function", "ACCEPTED")
        assert len(r["postCloseClaimContractHash"]) == 64
    if src["id"] in a["retained"]:
        assert decided and r["postClose"] == a["retained"][src["id"]]
    if src["population"] in a["primary"] and src["group"] == "changed":
        primary.append((src["scopes"], decided))
        if src["scopes"] and not decided and r["postClose"] != "NO_GMIR_CHANGE":
            sides = (src["before"], src["after"])
            ends = [s["instructions"][-1] for s in sides]
            ops = {i["opcode"] for s in sides for i in s["instructions"]} - {"COPY"}
            if (all(s["blocks"] == {"bb.0": []} for s in sides)
                    and all(i["opcode"] == "COPY" and i["outputs"][0].startswith("$") for i in ends)
                    and all(op.startswith("G_") and not op.startswith(("G_AMDGPU_", "G_INTRINSIC")) for op in ops)):
                assert r["observationSides"] == "2" and r["firstBlocker"] != "no observable output"
                assert all(check["exit"] == 0 for check in src["machineVerifier"])
                physical.add(k)
    if src["population"] in ("opcode-cases", "opcode-companions"):
        case = duties.pop((src["population"], src["origin"]))
        assert case["expected"] == src["expected"] == r["expected"]
        for j, side in enumerate(("before", "after")):
            recipe = cases["snapshots"][case[side]]
            data = snapshots[case[side]]
            assert capture.sha(Path(recipe["input"]).read_bytes()) == recipe["inputSHA256"]
            assert capture.sha(data) == recipe["sha256"] == src["inputSHA256"][j]
            assert capture.representation(data) == recipe["representation"] == src[side]["representation"]
            assert [arg.split("=", 1)[1] for arg in recipe["target"]] == [
                src[side][key] for key in ("triple", "cpu", "features")]
            body = capture.bodies(data)[case["function"]]
            live, = re.findall(r"liveins: (.*)", body)
            assert re.findall(r"\$\w+", live) == [i["inputs"][0] for i in src[side]["instructions"]
                                                 if i["opcode"] == "COPY" and i["inputs"][0].startswith("$")]
            facts = capture.observed(body)
            assert facts["observations"] == case["observations"]
            if side == "after":
                assert facts["operations"] == case["operations"]
                targets.extend(facts["operations"])
        assert (r["postG"], r["postGScope"], r["postGReplay"], r["postGFirstBlocker"]) == (
            r["postClose"], r["scope"], r["replay"], r["firstBlocker"])
        assert r["replay"] == ("REPLAY_REJECTED" if r["scope"] == "-" else "ACCEPTED")
        refusal = case["refusal"]
        if refusal:
            reasons = ("unsupported operand shape",) if "LLT" in refusal else {
                "target": ("capability unavailable", "target-mismatch"), "implicit operand": ("operand or effect",),
                "flags": ("unmodeled flag",), "extension proof": ("extension proof required for both operands",),
                "opcode": ("unmodeled-target-opcode",)}[refusal]
            assert any(reason in r["firstBlocker"] for reason in reasons)
        match = (r["postClose"], r["scope"]) == (case["expected"], case["scope"] or "-")
        assert r["opcodeDuty"] == ("PASS" if match else "FAIL")
        if not match:
            failed.add(case["id"])
assert len(targets) == batch["frozenFixtures"]["afterTargetInstructions"]
assert all(op["observedResults"] for op in targets)
assert sum(op["observedResults"] == [1] for op in targets) == batch["frozenFixtures"]["secondResultOnly"]
assert not duties and failed == set(batch["missingDecisions"] + batch["boundaryScopeMismatches"])
assert len(failed) == 31 and batch["state"] == "FAIL"
bound = h["primaryObservationLimits"]["undecidedSingleBlockPhysicalOutputs"]
assert {37, 227, 2025, 2082, 2298} <= physical
assert len(physical) == bound["distinctFilteredRows"]
assert Counter(rows[k]["postClose"] for k in physical) == bound["byVerdict"]
assert Counter(s for k in physical for s in frozen[k]["scopes"]) == bound["byFilter"]
assert all(set(frozen[k]["scopes"]) - {"fixed-vector"} for k in physical)
misses = 0
for name, percent in a["targetPercent"].items():
    values = [ok for scopes, ok in primary if name in scopes]
    target = h["targets"][name]
    assert (len(primary), sum(ok for _, ok in primary)) == (
        target["unfiltered"]["denominator"], target["unfiltered"]["decisions"])
    assert (len(values), sum(values)) == (target["denominator"], target["decisions"])
    shortfall = (len(values) * percent + 99) // 100 - sum(values)
    assert shortfall == target["shortfall"] > 0 and target["state"] == "FAIL"
    assert len(values) - sum(values) - shortfall == target["allowedMisses"]
    if name != "fixed-vector":
        misses += target["allowedMisses"]
    print(name, sum(values), "/", len(values), "shortfall", shortfall)
assert len(physical) - misses == bound["minimumAdditionalDecisions"]
assert bound["byVerdict"]["UNSUPPORTED"] - misses == bound["minimumFromUnsupported"]
assert h["state"] == h["stages"]["H"] == "FAIL" and h["release"] == "BLOCKED"
print("Unmet opcode duties", len(failed), "Release", h["release"])
out = Path(".build/phase25/H") / h["measurement"]["postClose"]["artifact"] / "coverage.json"
out.parent.mkdir(parents=True, exist_ok=True)
out.write_bytes(raw)
print(out, sha256(raw).hexdigest())
PY
```

## Reading the tables

* [functions-H.tsv](functions-H.tsv) has one line per frozen ID in Stage A order.
  `archive` is the earlier corpus5 status where available. `expected` is the frozen
  obligation when specified. `postG` and `postClose` are the measured verdicts.
  `contract` compares the two nonempty hashes or says `unpaired` when either is missing.
  `postGScope` and `postGReplay` give the earlier evidence level and replay outcome.
  Compare `postGFirstBlocker` with `firstBlocker` to find diagnostic changes
  even when the verdict held. No change is hidden by shortening FP diagnostics.
  The final two groups of columns give the post-G and post-Close command
  costs for each K, including rejected replay attempts. Each group includes
  the full contract digest for a function decision. A dash in a
  `ClaimContractHash` column means there is no function decision in that run.
  A slice or unchanged result can still have a contract.
  `filters` lists the frozen scope memberships. `observationSides` counts endpoints
  with a nonempty printed observation list after Close, including ordered effects.
  It cannot establish a valid contract. `observationLimit` marks the primary
  rows used in the [minimum deficit calculation](limitations.md#what-still-prevents-release).
  Select `restricted` for the first three filters and all three markers
  for ordinary memory and pointers. All unqualified result fields describe
  post-Close. A dash denotes no field.
  `opcodeDuty` compares each core and companion result with the frozen sign
  and scope. P and R require an accepted strict replay of the function.
  B requires the stated refusal reason and null scope. A replayed ValueSlice
  with the expected refusal reason still misses that scope. These are H checks
  of the reported rows. CI's original `packageC` covers only 39 obligations.
  H cannot recheck the complete proof or import from the merged table alone.
  Only the first FP diagnostic is shown before repeated unresolved sites.
  The artifact keeps the entire `firstBlocker`, `exactFPCause`, assumptions and evidence path.
* [metrics-H.tsv](metrics-H.tsv) labels the two measured revisions G and Close.
  Select the same population, axis, key and set for both. `n` is the set size.
  `percent` is 100 times decisions divided by n for changed sets. `unfiltered`
  gives the matching decision count and denominator before filtering.
  An absent filter has zero members and no rate. A dash denotes an undefined statistic.
  Columns for all three cache measures are CI pending for every key. No hit counter,
  cold run or warm run is present. A disabled proof cache gives no reuse estimate.
  For every key, deltas against the H trunk and Stage A are CI pending.
  `baselines.productMatches` records why only G and Close can be shown.
* A whole comparison contributes once to each distinct family, target opcode or LLT
  on either side. Pass lists stay intact. [Family resolution](diagnosis.py)
  uses the H trunk registry for both runs and preserves the printed IDs of unknown
  intrinsics. `type` includes exact scalar, pointer and vector spellings.
  `shape` distinguishes presence of vector types. These are overlapping
  views of the frozen classifications, with no format inference or causal attribution.
  `phase27` and `phase28` select the two existing workload registries.
* Each key reports unchanged, invalid and noncomparable inputs separately when
  present. Add these three sets to `unfiltered` to account for every input
  of that key. A structural invalid can produce a verdict of UNSUPPORTED.
  `common` and `new` select the same IDs in both runs by whether both runs decided
  them or only post-Close did. These two sets overlap the changed rows and
  have no independent coverage target. Membership in `common` compares
  decisions by input identity and makes no claim of contract identity.
  The [benchmark](benchmark.py) records per-process GNU time wall milliseconds
  and peak RSS in KiB. `verify` covers diff, `replay` includes all replay attempts
  and `claimReplay` takes only strict replays of function claims. Rejections on
  nonclaims are counted in `replayRejected`. No row is skipped and neither table
  contains a tool error. Times include startup and cannot be added across overlapping keys.

## Check replay costs and contract hashes

With only the repository, check the [function table](functions-H.tsv) against
the [release ledger](results-H.json). Count repeated pass boundaries separately
for cost and once per distinct digest for the intersection. This checks the
reported measurements. Reconstructing the propositions still requires the
[raw evidence](limitations.md#contract-identity).

```bash
python3.13 -B -S - <<'PY'
from collections import Counter, defaultdict
from pathlib import Path
from statistics import median
import csv, json

docs = Path("docs/pre-isel")
h = json.loads((docs / "results-H.json").read_bytes())
identity = h["comparison"]["inputAndContractIdentity"]
with (docs / "functions-H.tsv").open() as stream:
    rows = list(csv.DictReader(stream, delimiter="\t"))
assert [int(r["K"]) for r in rows] == list(range(h["functions"]))
hashes = {}
for run, replay in (("postG", "postGReplay"), ("postClose", "replay")):
    key = run + "ClaimContractHash"
    claims = [r for r in rows if r[run] in ("PROVED", "REFUTED")]
    assert all((r[key] != "-") == (r[run] in ("PROVED", "REFUTED")) for r in rows)
    assert all(r[replay] == "ACCEPTED" and len(r[key]) == 64 for r in claims)
    assert Counter(r[run] for r in claims) == h["measurement"][run]["strictReplay"]
    hashes[run] = {r[key] for r in claims}
    assert len(hashes[run]) == identity["distinctFunctionContractHashes"][run]
    elapsed = sum(int(r[run + "ReplayMs"]) for r in claims)
    assert elapsed == h["measurement"][run]["claimReplaySumMs"]
    print(run, len(claims), elapsed, "ms")
assert len(hashes["postG"] & hashes["postClose"]) == identity["sharedFunctionContractHashes"] == 0

# Separate the retained claims from the three observed scopes of the opcode duties.
groups = defaultdict(list)
for r in rows:
    if r["expected"] == "-":
        continue
    assert (r["postG"], r["postGScope"], r["postGReplay"]) == (r["postClose"], r["scope"], r["replay"])
    if r["id"] in h["retained"]:
        assert r["postClose"] == h["retained"][r["id"]]
        groups["Retained"].append(r)
    else:
        assert r["opcodeDuty"] in ("PASS", "FAIL")
        groups[{"Function": "Opcode functions", "ValueSlice": "Opcode slices", "-": "Null scope"}[r["scope"]]].append(r)
counts = h["comparison"]["frozenExpectationsInBothRuns"]
assert {name: len(part) for name, part in groups.items()} == {
    "Retained": counts["acceptedFunctionReplays"]["retained"],
    "Opcode functions": counts["acceptedFunctionReplays"]["opcode"],
    "Opcode slices": counts["acceptedSliceReplays"], "Null scope": counts["rejectedNullScopeReplays"]}
lines = (docs / "limitations.md").read_text().splitlines()
for name, part in groups.items():
    for run in ("postG", "postClose"):
        cells = [name, str(len(part)), run[4:]]
        for cmd in ("Verify", "Replay"):
            ms = sorted(int(r[run + cmd + "Ms"]) for r in part)
            peak = max(int(r[run + cmd + "PeakKiB"]) for r in part)
            cells.extend(f"{v:,.0f}" for v in (sum(ms), median(ms), ms[(95 * len(ms) - 1) // 100], peak))
        assert "| " + " | ".join(cells) + " |" in lines, cells
PY
```

Post-G gives 1,547 claims and 5,681,790 ms of strict replay.
Post-Close gives 1,613 claims and 5,958,940 ms.

## Regenerate the two tables

Use Python 3.13 with the H trunk product and this documentation patch.
Set `ARTIFACTS` to the parent of the unpacked `pre-isel-51797979425-1` and
`pre-isel-51815135920-1` directories. Each contains `summary.json` and
`functions.jsonl`. The following reads those CI results without starting the product.
It verifies both pairs of hashes, rebuilds the expected ordered-access metadata,
checks frozen fields, replay outcomes and the full opcode list, then reproduces the aggregates.
It counts [frozen verdicts](limitations.md#decisions-with-and-without-a-frozen-expectation)
and named assumptions of every function decision and checks that
each metric has the same population, group and denominator in the two tables.
It checks the population fractions in [acceptance](acceptance.md#decisions-and-thresholds)
and the opcode duties by [pass](limitations.md#expanded-opcode-obligations)
and [assigned opcode](limitations.md#which-opcode-obligations-ci-enforces) against both runs.
It also counts the [combined deficit](limitations.md#combined-effect-on-the-four-targets)
and checks which missing target models occur in the undecided opcode cases.
It reconstructs both single-function load comparisons, checks the source hashes
against the Phase 2.11 workload registry and derives the expected job names.
The job log supplies the peak memory failure, without the ratios or captured MIR.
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
import families
import region_graph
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
    by_expectation = defaultdict(Counter)
    for k, (r, src) in enumerate(zip(rows, frozen, strict=True)):
        expected = src.copy()
        if label == "postClose":
            for side in p.SIDES:
                expected[side] = diagnosis.ordered_accesses(src[side])
                if expected[side] != src[side]:
                    changes.append((k, side))
        assert all(r[key] == value for key, value in expected.items()), k
        assert r["evidence"] == f"{k % b.SHARDS}/raw/{k}"
        assert (r["replay"], r["replayExit"]) in (("ACCEPTED", 0), ("REPLAY_REJECTED", 1))
        assert not r.get("expectationError") and r["verdict"] != "TOOL_ERROR"
        if r["verdict"] in b.DECISIONS:
            assert (r["scope"], r["direction"], r["exit"]) == ("Function", "new_refines_old", 0)
            assert (r["replay"], r["replayExit"]) == ("ACCEPTED", 0) and r["contractHash"]
            assert r.get("expected") == src.get("expected") in (None, r["verdict"])
            by_expectation["unspecified" if src.get("expected") is None else "matched"][r["verdict"]] += 1
            instructions = [i for side in p.SIDES for i in r[side]["instructions"]]
            access = any(i["memory"] for i in instructions)
            physical = any(i["opcode"] == "COPY" and i["inputs"][0].startswith("$") for i in instructions)
            assert access == ("memory-interference:no-other-agent" in r["assumptions"])
            assert access == ("memory-bytes:defined-or-poison" in r["assumptions"])
            assert physical == ("entry:gmir-entry-v2" in r["assumptions"])
        else:
            assert r["firstBlocker"]
        assert ledger["retained"].get(r["id"], r["verdict"]) == r["verdict"]
    assert b.summarize(rows, ledger["denominators"]) == summary["populations"] == run["populations"]
    assert summary["stageBase"] == ledger["stageBase"] and not summary["identity"]["baseline"]
    assert Counter(r["verdict"] for r in rows) == run["allRows"]
    assert Counter(r["replay"] for r in rows) == run["replay"]
    assert len(ledger["retained"]) == run["retained"]
    assert Counter(r["verdict"] for r in rows if r["verdict"] in b.DECISIONS) == run["strictReplay"]
    assert sum(r["replayMs"] for r in rows if r["verdict"] in b.DECISIONS) == run["claimReplaySumMs"]
    assert by_expectation == record["comparison"]["functionClaimsByFrozenExpectation"][label]
    named = record["comparison"]["functionClaimsByReportedAssumptions"]
    assert Counter(tuple(r["assumptions"]) for r in rows if r["verdict"] in b.DECISIONS) == {
        tuple(group["names"]): group[label] for group in named}
    assert b.package_c(rows) == summary["packageC"] == run["originalPackageC"]
    assert summary["packageC"]["state"] == "PASS"
    counts = record["comparison"]["frozenExpectationsInBothRuns"]
    required = [r for r in rows if r.get("expected") is not None]
    assert len(required) == counts["rows"] == 100
    assert sum(r["exit"] == 0 for r in required) == counts["verifyExitZero"] == len(required)
    assert Counter((r["scope"], r["replayExit"]) for r in required) == {
        ("Function", 0): sum(counts["acceptedFunctionReplays"].values()),
        ("ValueSlice", 0): counts["acceptedSliceReplays"], (None, 1): counts["rejectedNullScopeReplays"]}
    tables.append(rows)
assert changes == [(k, side) for k in range(3920, 3928) for side in p.SIDES]
before, after = tables
assert [k for k, r in enumerate(after) if r["verdict"] == "REFUTED" and frozen[k].get("expected") is None] == [
    170, 387, 390, 410, 427, 430, 450, *range(642, 652), 655, 1953, 5070, 5488, 5491, 5511, 6171]
assert after[170]["sourceSHA256"] == after[6171]["sourceSHA256"]
assert all(x != y for x, y in zip(after[170]["inputSHA256"], after[6171]["inputSHA256"], strict=True))
assert Counter(r["scope"] for r in after if r["replay"] == "ACCEPTED") == {
    "Function": 1613, "ValueSlice": 1398, None: 1514}

# Compare actual products separately from the Stage A baseline flag.
assert p.product() == record["baselines"]["trunk"]["product"] == record["baseProduct"]
assert record["base"] == record["baselines"]["trunk"]["revision"]
for label, run in record["measurement"].items():
    for role in ("trunk", "frozen"):
        base = record["baselines"][role]
        assert not record["baselines"]["productMatches"][label][role]
        assert all(run["identity"]["product"][key] != digest for key, digest in base["product"].items())
common = [(x, y) for x, y in zip(before, after, strict=True) if x["verdict"] in b.DECISIONS]
assert all(x["verdict"] == y["verdict"] and x["direction"] == y["direction"]
           and x["assumptions"] == y["assumptions"] for x, y in common)
assert len(common) == record["comparison"]["commonClaims"]
assert len(common) == record["comparison"]["commonClaimsWithSameAssumptions"]
access_name = "memory-interference:no-other-agent"
mem = {k: r for k, r in enumerate(after)
       if r["verdict"] in b.DECISIONS and "ordinary-memory-pointer" in r["scopes"]}
assert Counter((r["population"], access_name in r["assumptions"]) for r in mem.values()) == {
    ("llvm", True): 246, ("llvm", False): 39, ("history", True): 36, ("history", False): 9}
gains = [k for k in mem if before[k]["verdict"] not in b.DECISIONS]
assert gains == [138, 1288, 1289, 1299, *range(1866, 1871), 1888, 3384]
assert [k for k in gains if access_name in mem[k]["assumptions"]] == [138]
assert not any(x["contractHash"] == y["contractHash"] for x, y in common)
differences = Counter(k for x, y in common for k in x.keys() | y.keys()
                      if k not in x or k not in y or x[k] != y[k])
assert differences == record["comparison"]["commonClaimFieldDifferences"]
assert differences["contractHash"] == len(common)
assert not differences.keys() - {"contractHash", "verifyMs", "verifyPeakKiB", "replayMs", "replayPeakKiB"}

# Distinct passes can produce the same pair. Keep the frozen row and replay for each pass.
identity = record["comparison"]["inputAndContractIdentity"]
hashes = {}
for label, rows in zip(("postG", "postClose"), tables):
    assert len({r["id"] for r in rows}) == len(rows) == ledger["functions"]
    inputs = defaultdict(list)
    for k, r in enumerate(rows):
        inputs[tuple(r["inputSHA256"])].append(k)
    assert len(inputs) == identity["distinctInputPairs"]
    repeated = [indices for indices in inputs.values() if len(indices) > 1]
    for i, j in repeated:
        x, y = rows[i], rows[j]
        assert x["population"] == y["population"] == "llvm"
        assert x["stage"] != y["stage"] and x["evidence"] != y["evidence"]
        assert all(x[f] == y[f] for f in ("source", "function", "verdict", "contractHash", "scope", "replay"))
    assert Counter(rows[i]["verdict"] for i, j in repeated) == identity["repeatedPairsByVerdict"]
    assert [pair for pair in repeated if rows[pair[0]]["verdict"] in b.DECISIONS] == identity["repeatedDecisionIndices"]
    hashes[label] = {r["contractHash"] for r in rows if r["verdict"] in b.DECISIONS}
    assert len(hashes[label]) == identity["distinctFunctionContractHashes"][label]
assert len(hashes["postG"] & hashes["postClose"]) == identity["sharedFunctionContractHashes"] == 0

# Resolve printed operations with the H registry. CI contract bodies are absent.
registry = record["comparison"]["commonClaimsByTrunkRegistry"]
assert region_graph.declarations() == registry["opcodeTable"]
assert families.model_digest("amdgpu-gmir-v1") == registry["amdgpu-gmir-v1"]
endpoints = defaultdict(Counter)
for _, row in common:
    sides = [s for s in p.SIDES if any(families.target_operation(families.original_opcode(i))
                                       for i in row[s]["instructions"])]
    key = "both" if len(sides) == 2 else sides[0] if sides else "neither"
    endpoints[key][row["verdict"]] += 1
assert endpoints == registry["endpointsWithTargetOperation"]

transitions = Counter(x["verdict"] + " -> " + y["verdict"] for x, y in zip(before, after))
assert transitions == record["comparison"]["postGToPostClose"]
stable = [(x, y) for x, y in zip(before, after)
          if x["verdict"] == y["verdict"] and x["firstBlocker"] != y["firstBlocker"]]
assert all(y["population"] == "llvm" and y["stage"] == "legalizer" for x, y in stable)
assert Counter(y["verdict"] for x, y in stable) == record["comparison"]["sameVerdictChangedBlocker"]
assert [k for k, (x, y) in enumerate(zip(before, after)) if x["replay"] != y["replay"]] == [138]
assert before[138]["verdict"] == "UNSUPPORTED" and after[138]["verdict"] == "PROVED"
assert Counter(x["scope"] for x, y in zip(before, after)
               if x["verdict"] not in b.DECISIONS and y["verdict"] in b.DECISIONS) == {
    "ValueSlice": 65, None: 1}
budgets = [{k: r["firstBlocker"] for k, r in enumerate(rows)
            if (r["firstBlocker"] or "").startswith(("verifier-limit", "Lean budget", "DAG exceeds"))}
           for rows in tables]
assert len(budgets[1]) == 85 and budgets[1].items() <= budgets[0].items()
assert budgets[0].keys() - budgets[1].keys() == {637, 5698}

# Reconcile elapsed times on the same primary inputs. Include nonclaim replays.
primary_rows = [k for k, r in enumerate(after) if r["population"] in ledger["primary"] and r["group"] == "changed"]
costs = record["comparison"]["primaryUncachedCosts"]
parts = defaultdict(list)
for k in primary_rows:
    old, new = (rows[k]["verdict"] in b.DECISIONS for rows in tables)
    assert not old or new
    parts["common" if old else "new" if new else "undecidedInBoth"].append(k)
for name in ("common", "new", "undecidedInBoth"):
    indices = parts[name]
    times = {run + cmd.title() + "Ms": sum(rows[k][cmd + "Ms"] for k in indices)
             for run, rows in zip(("postG", "postClose"), tables) for cmd in ("verify", "replay")}
    assert dict(rows=len(indices), **times) == costs[name]
long = [k for k in parts["undecidedInBoth"] if before[k]["verifyMs"] >= 600000]
assert costs["undecidedInBothPostGVerifyAtLeastTenMinutes"] == dict(
    indices=long, postGVerifyMs=sum(before[k]["verifyMs"] for k in long),
    postCloseVerifyMs=sum(after[k]["verifyMs"] for k in long))
assert all(before[k][f] == after[k][f] for k in long for f in ("verdict", "firstBlocker"))
assert sum(after[k]["verifyMs"] - before[k]["verifyMs"] for k in primary_rows if k not in long) == 30630
assert [k for k in primary_rows if after[k]["verifyMs"] >= 600000] == [2716, 3050]
for cmd in ("verify", "replay"):
    assert max(primary_rows, key=lambda k: after[k][cmd + "Ms"]) == 3050
    assert max(primary_rows, key=lambda k: after[k][cmd + "PeakKiB"]) == 2716

# Link each reported load transition to its own function in capture order.
reg = record["regression"]
loads = {k: r for k, (old, r) in enumerate(zip(before, after))
         if (old["verdict"], r["verdict"]) == (reg["from"], reg["to"])}
assert len(loads) == len(reg["unexplained"]) == 2
captures = p.unpack(p.HERE / "captures.json.xz")
for item in reg["unexplained"]:
    r = loads.pop(item["K"])
    old = before[item["K"]]
    assert r["function"] == item["function"] and r["direction"] == reg["direction"]
    assert r["stage"] == "legalizer" and old["inputSHA256"] == r["inputSHA256"]
    assert all(x["scope"] == "ValueSlice" and x["replay"] == "ACCEPTED" for x in (old, r))
    assert old["firstBlocker"] == "unmodeled-multi-result"
    assert r["firstBlocker"] == "memory: block 0 has no proof with these rules"
    for label, row in zip(("postG", "postClose"), (old, r)):
        assert item["benchmark"][label] == {key: row[key] for key in ("verifyMs", "verifyPeakKiB")}
    source = r["source"]
    workload, = [w for w in memory.registry() if w["source"] == source]
    assert workload["capture"]["source"] == r["sourceSHA256"] == item["sourceSHA256"]
    assert p.sha(captures["sources"][source].encode()) == item["sourceSHA256"]
    capture, = [c for c in captures["records"] if (c["path"], c["stage"]) == (source, r["stage"])]
    for side, digest in zip(p.SIDES, r["inputSHA256"], strict=True):
        header, bodies = memory.functions(capture[side]["text"])
        assert p.sha((header + bodies[r["function"]]).encode()) == digest == item["preIselInputSHA256"][side]
        assert p.sha(bodies[r["function"]].encode()) == item["machineFunctionSHA256"][side]
        index = list(bodies).index(r["function"])
        part = index // memory.PART
        assert index == item["captureIndex"] and memory.PART == 12
        assert (part + 1) * memory.PART <= len(bodies)
        assert item["phase211Job"] == f'{workload["name"]}-{part}'
limit = reg["increase"]
notes = json.loads(Path("docs/phase211/changes.json").read_bytes())["performance"][limit["key"]]
assert notes["reason"] and notes["disposition"] and notes["maxGrowth"] == limit["maxGrowth"]

# Compare observations separately from the product's first diagnostic.
for label, rows in zip(("postG", "postClose"), tables):
    empty, restricted, diagnostics, overlap = Counter(), Counter(), 0, 0
    other_memory = []
    limits = {}
    for k, r in enumerate(rows):
        if r["population"] not in ledger["primary"] or r["group"] != "changed":
            continue
        reason = r["firstBlocker"] == "no observable output"
        diagnostics += reason
        sides = [r[s] for s in p.SIDES]
        if all(len(s["blocks"]) == 1 and not s["observations"] for s in sides):
            assert r["verdict"] not in b.DECISIONS
            overlap += reason
            empty.update(["unfiltered", *r["scopes"]])
            if all(not i["opcode"].startswith("G_INTRINSIC") and not i["memory"]
                   and not any(t.startswith("$") for t in i["outputs"]) for s in sides for i in s["instructions"]):
                restricted.update(["unfiltered", *r["scopes"]])
                limits[k] = "restricted"
            elif "ordinary-memory-pointer" in r["scopes"]:
                other_memory.append(k)
                ids = {p.intrinsic_id(i["arguments"]) for s in sides for i in s["instructions"]}
                if "update.dpp" in ids:
                    limits[k] = "update.dpp"
                else:
                    assert ids & {"ds.append", "ds.consume"}
                    limits[k] = "ordered LDS"
    assert other_memory == [3909, 3910, 3912, 3913, 4038, 4039, 4040, 4041]
    observations = dict(noObservableOutput=diagnostics, emptySingleBlock=empty,
                        both=overlap, withoutIntrinsicsMemoryOrPhysicalWrites=restricted)
    assert observations == record["measurement"][label]["observations"]

undecided = [r for r in after if r["population"] in ledger["primary"] and r["group"] == "changed"
             and r["verdict"] not in b.DECISIONS]
assert Counter(sum(bool(r[s]["observations"]) for s in p.SIDES) for r in undecided) == {0: 739, 2: 2058}
observed = [r for r in undecided if all(r[s]["observations"] for s in p.SIDES)]
assert Counter(r["verdict"] for r in observed) == {
    "UNSUPPORTED": 1517, "UNKNOWN": 281, "NO_GMIR_CHANGE": 221,
    "INVALID_INPUT": 15, "REGIONS_PROVED": 12, "REGIONS_REFUTED": 12}
missing = [r for r in observed if r["firstBlocker"] == "no observable output"]
assert Counter(r["verdict"] for r in missing) == {"UNSUPPORTED": 124}
pc = {"S_SETPC_B64_return", "S_SETPC_B64"}
assert pc.isdisjoint(region_graph.RETURNS)
transfers = Counter()
other = set()
for r in missing:
    old, new = (r[s]["observations"] for s in p.SIDES)
    op = old[0].split()[0]
    if op in pc:
        assert old == new and len(old) == 1
        transfers[op, "implicit " in old[0]] += 1
    else:
        other.add(r["id"])
assert transfers == {("S_SETPC_B64_return", True): 41, ("S_SETPC_B64_return", False): 1,
                     ("S_SETPC_B64", True): 39, ("S_SETPC_B64", False): 25}
assert [k for k, r in enumerate(after) if r["id"] in other] == [
    1350, 3845, *range(3880, 3886), *range(3920, 3928), 3954, 3955]
assert Counter(r["undecidedCause"] for r in observed if r["verdict"] == "UNKNOWN") == {
    "proof search exhausted": 103, "sequential block relation open": 93, "proof budget": 85}
for scope in ("unfiltered", *ledger["targetPercent"]):
    part = [r for r in observed if scope == "unfiltered" or scope in r["scopes"]]
    unknown = [r for r in part if r["verdict"] == "UNKNOWN"]
    counts = dict(undecided=len(part), unknown=len(unknown),
                  unknownCauses=Counter(r["undecidedCause"] for r in unknown))
    assert counts == record["postClosePrimaryUndecidedWithBothObservationLists"][scope]

for scope, percent in ledger["targetPercent"].items():
    row = record["targets"][scope]
    result = record["measurement"]["postClose"]["populations"]["gfx1250"][scope]
    assert all(row[k] == v for k, v in result.items())
    n = result["denominator"]
    minimum = (n * percent + 99) // 100
    assert minimum == row["minimumDecisions"] and minimum - result["decisions"] == row["shortfall"]
    blocked = restricted[scope] + (len(other_memory) if scope == "ordinary-memory-pointer" else 0)
    by_pass = Counter(after[k]["stage"] for k, kind in limits.items() if scope in after[k]["scopes"]
                      and (kind == "restricted" or scope == "ordinary-memory-pointer"))
    assert by_pass == row["unobservableOrProhibitedByPass"] and sum(by_pass.values()) == blocked
    assert blocked == row["unobservableOrProhibited"] and n - minimum == row["allowedMisses"]
    assert blocked - (n - minimum) == row["minimumExcessMisses"] > 0

# Count overlapping rows only once in the lower bound.
bound = record["primaryObservationLimits"]
filtered = [r for r in undecided if r["scopes"]]
assert all(set(r["scopes"]) - {"fixed-vector"} for r in filtered)
assert sum("fixed-vector" in r["scopes"] for r in filtered) == 865
unsupported = sum(r["verdict"] == "UNSUPPORTED" for r in filtered)
misses = sum(t["allowedMisses"] for scope, t in record["targets"].items() if scope != "fixed-vector")
assert bound["allFilteredUndecided"] == dict(
    rows=len(filtered), unsupported=unsupported, maximumDistinctMisses=misses,
    minimumAdditionalDecisions=len(filtered) - misses, minimumFromUnsupported=unsupported - misses)

sets = {s: {k for k in limits if s in after[k]["scopes"]} for s in ledger["targetPercent"]}
vectors = sets.pop("fixed-vector")
union = set.union(*sets.values())
assert len(union) == sum(map(len, sets.values())) == bound["distinctFilteredRows"]
assert vectors <= union
assert {s: len(rows & vectors) for s, rows in sets.items()} == bound["fixedVectorOverlap"]
targets = record["targets"]
assert len(vectors & sets["integer"]) - targets["integer"]["allowedMisses"] >= targets["fixed-vector"]["minimumExcessMisses"]
assert sum(targets[s]["minimumExcessMisses"] for s in sets) == bound["minimumDistinctDecisionsRequiredWithinLimits"]

# A changed printed body can still yield NO_GMIR_CHANGE. Keep these in the denominator.
same = record["comparison"]["primaryChangedNoGMIRChangeBothRuns"]
indices = [k for k in primary_rows if after[k]["verdict"] == "NO_GMIR_CHANGE"]
assert len(indices) == same["unfiltered"] and union.isdisjoint(indices)
for rows in tables:
    assert indices == [k for k in primary_rows if rows[k]["verdict"] == "NO_GMIR_CHANGE"]
    for k in indices:
        r = rows[k]
        assert r["contractHash"] and r["scope"] is None and r["replay"] == "ACCEPTED"
        assert all(r[s]["observations"] for s in p.SIDES)
assert sum(bool(after[k]["scopes"]) for k in indices) == same["inAnyFilter"]
assert Counter(s for k in indices for s in after[k]["scopes"]) == same["byFilter"]
passes = Counter(after[k]["stage"] for k in indices if "integer" in after[k]["scopes"])
assert passes == same["integerByPass"]
assert passes.total() - targets["integer"]["allowedMisses"] == same["minimumIntegerDecisionsRequired"]
for rows in tables:
    reasons = Counter(rows[k]["firstBlocker"].partition(":")[0] for k in indices if "integer" in rows[k]["scopes"])
    assert reasons == same["integerFirstBlockers"]

# Each filter allows misses only once across the two disjoint groups.
joint = bound["combinedWithFilteredNoGMIRChange"]
combined = union | {k for k in indices if after[k]["scopes"]}
assert len(combined) == joint["distinctRows"] == len(union) + same["inAnyFilter"]
members = {s: {k for k in combined if s in after[k]["scopes"]} for s in targets}
needed = {s: len(ids) - targets[s]["allowedMisses"] for s, ids in members.items()}
assert needed == joint["minimumDecisionsByFilter"]
ints, fp, mem = (members[s] for s in ("integer", "exact-fp", "ordinary-memory-pointer"))
assert ints | fp | mem == combined and ints.isdisjoint(fp | mem)
assert sorted(fp & mem) == joint["exactFPAndMemoryOverlap"]
assert sum(needed[s] for s in sets) - len(fp & mem) == joint["minimumDistinctDecisions"]

different = [k for k in indices if after[k]["before"]["instructions"] != after[k]["after"]["instructions"]]
assert len(indices) - len(different) == same["equalInstructionLists"]
diffs = same["differentInstructionLists"]
assert different == sorted(diffs["addressSpaceCast"] + diffs["volatile"])
for k in diffs["addressSpaceCast"]:
    old, new = (after[k][s]["instructions"] for s in p.SIDES)
    assert [dict(i, opcode="G_BITCAST") if i["opcode"] == "G_ADDRSPACE_CAST" else i for i in old] == new
for k in diffs["volatile"]:
    assert after[k]["firstBlocker"] == "volatile-effect"
    for s in p.SIDES:
        assert any(i["opcode"] == "G_LOAD" and "volatile" in i["memory"] for i in after[k][s]["instructions"])

# Even if every other row succeeds, the three filters together allow at
# most the sum of their miss allowances in the union. Count shared IDs once.
observed_bound = bound["undecidedWithBothObservationLists"]
for part, expected in ((observed, observed_bound),
                       ([r for r in observed if r["verdict"] == "UNSUPPORTED"], observed_bound["unsupported"])):
    groups = {s: {r["id"] for r in part if s in r["scopes"]} for s in targets}
    if part is not observed:
        assert all(len(ids) == expected[s] for s, ids in groups.items())
    del groups["fixed-vector"]
    fp, memory_ids = groups["exact-fp"], groups["ordinary-memory-pointer"]
    assert groups["integer"].isdisjoint(fp | memory_ids)
    assert len(fp & memory_ids) == expected["exactFPAndMemoryOverlap"]
    misses = sum(targets[s]["allowedMisses"] for s in groups)
    assert len(set.union(*groups.values())) - misses == expected["minimumAdditionalDecisions"]

# Score all frozen core and companion obligations, independently of summary.packageC.
cases = b.OPCODES["cases"] + b.OPCODES["companions"]
pairs = {x["id"]: x for x in cases}
assert len(pairs) == len(cases) == 82 and len(b.OPCODES["cases"]) == 78
core = {x["id"][:-2] for x in b.OPCODES["cases"]}
assert len(core) == 26 and {f"{k}-{s}" for k in core for s in "PRB"} == {x["id"] for x in b.OPCODES["cases"]}
duties, real = {}, defaultdict(list)
by_pass = defaultdict(Counter)
for old, r in zip(before, after, strict=True):
    if r["population"] not in ("opcode-cases", "opcode-companions"):
        continue
    assert all(old[field] == r[field] for field in (
        "id", "inputSHA256", "command", "verdict", "scope", "exit", "direction",
        "firstBlocker", "assumptions", "replay", "replayExit"))
    if r["scope"] is None:
        assert old["contractHash"] is r["contractHash"] is None and r["replay"] == "REPLAY_REJECTED"
    else:
        assert old["contractHash"] and r["contractHash"] and old["contractHash"] != r["contractHash"]
        assert r["replay"] == "ACCEPTED"
    name = r["origin"]
    pair = pairs[name]
    assert name not in duties and (r["function"], r["stage"]) == (pair["function"], pair["stage"])
    snapshots = [b.OPCODES["snapshots"][pair[side]] for side in p.SIDES]
    assert r["inputSHA256"] == [s["sha256"] for s in snapshots]
    assert r["command"] == [s["runPass"] for s in snapshots]
    assert r["expected"] == pair["expected"] and r["exit"] == 0 and r["direction"] == "new_refines_old"
    refusal = pair["refusal"]
    if refusal:
        reasons = ("unsupported operand shape",) if "LLT" in refusal else {
            "target": ("capability unavailable", "target-mismatch"), "implicit operand": ("operand or effect",),
            "flags": ("flag",), "extension proof": ("extension proof",), "opcode": ("unmodeled-target-opcode",)}[refusal]
        assert r["verdict"] == "UNSUPPORTED" and r["refusal"] == refusal
        assert any(s in r["firstBlocker"] for s in reasons)
    elif r["verdict"] in b.DECISIONS:
        assert r["assumptions"] == ["entry:gmir-entry-v2"] and r["contractHash"]
    match = r["verdict"] == pair["expected"] and r["scope"] == pair["scope"]
    duties[name] = "PASS" if match else "FAIL"
    by_pass[r["stage"]][pair["expected"], match] += 1
    if match and r["verdict"] == "PROVED" and r["command"] == ["none", r["stage"]]:
        real[pair["opcode"]].append(name)
assert duties.keys() == pairs.keys()
for stage, counts in by_pass.items():
    columns = []
    for sign in ("PROVED", "REFUTED", "UNSUPPORTED"):
        met = counts[sign, True]
        columns.append(f"{met}/{met + counts[sign, False]}")
    columns.append(f"{sum(n for (_, ok), n in counts.items() if ok)}/{counts.total()}")
    assert "| " + " | ".join([stage, *columns]) + " |" in (p.HERE / "limitations.md").read_text()
batch = record["expandedOpcodeBatch"]
observed = batch["observed"]
by_opcode = defaultdict(Counter)
multiple = []
for pair in cases:
    name = pair["id"]
    ok = duties[name] == "PASS"
    counts = by_opcode[pair["opcode"]]
    counts[name[-1] if pair in b.OPCODES["cases"] else "companion", ok] += 1
    if pair["expected"] == "PROVED":
        ops = pair["operations"]
        if len(ops) > 1:
            multiple.append(name)
        left, right = [b.OPCODES["snapshots"][pair[s]] for s in p.SIDES]
        if right["runPass"] != "none":
            assert left["inputSHA256"] == right["inputSHA256"]
            assert [left["runPass"], right["runPass"]] == ["none", pair["stage"]]
            assert pair["opcode"] in {op["opcode"] for op in ops}
            counts["real", ok] += 1
assert multiple == observed["positivesWithMultipleTargetInstructions"]
assert len(by_opcode) == batch["required"]["operations"]
assert sum(all(ok for _, ok in c) for c in by_opcode.values()) == observed["opcodesMeetingAllAssignedOutcomes"]
total = sum(by_opcode.values(), Counter())
assert total["real", True] == observed["realPassPairsProved"] == sum(map(len, real.values()))
assert total["real", True] + total["real", False] == observed["realPassPairs"]
lines = (p.HERE / "limitations.md").read_text().splitlines()
for op, counts in (by_opcode | {"Total": total}).items():
    cells = [op.removeprefix("G_AMDGPU_")]
    for kind in ("P", "R", "B", "companion", "real"):
        met = counts[kind, True]
        n = met + counts[kind, False]
        cells.append(f"{met}/{n}" if n else "—")
    assert "| " + " | ".join(cells) + " |" in lines, op
assert len(b.OPCODES["companions"]) == batch["required"]["companions"]
original = {name for _, name in b.PACKAGE_C}
assert len(original) == 39 and all(duties[name] == "PASS" for name in original)
assert Counter(duties[name] for name in duties.keys() - original) == batch["observed"]["outsideOriginalCICheck"]
addendum = {x["opcode"] for x in b.OPCODES["cases"] if x["id"][0] in "GHIJ"}
primary = batch["primaryChangesWithAddendumOpcodes"]
assert len(addendum) == 8
for rows in tables:
    hits = {k: r for k, r in enumerate(rows) if r["population"] in ledger["primary"] and r["group"] == "changed"
            and any(i["opcode"] in addendum for s in p.SIDES for i in r[s]["instructions"])}
    assert len(hits) == primary["distinctRows"]
    assert all(r["scopes"] == ["integer"] and r["verdict"] == "UNSUPPORTED" for r in hits.values())
    assert [k for k, r in hits.items() if all(r[s]["observations"] for s in p.SIDES)] == primary["bothObservationLists"]
    assert [k for k, r in hits.items() if not any(r[s]["observations"] for s in p.SIDES)] == primary["emptyObservationLists"]
    assert [k for k, r in hits.items() if r["scope"] == "ValueSlice" and r["replay"] == "ACCEPTED"] == primary["bothObservationLists"]
core_rows = [r for r in after if r["population"] == "opcode-cases"]
boundaries = [r for r in core_rows if r["refusal"]]
assert Counter(r["verdict"] for r in core_rows) == batch["observed"]["coreVerdicts"]
assert len(boundaries) == batch["observed"]["boundaryUnsupported"] == batch["required"]["boundaries"]
assert Counter(r["scope"] for r in boundaries) == {
    None: batch["observed"]["boundaryNullScope"], "ValueSlice": batch["observed"]["boundaryValueSlice"]}
assert all(r["replay"] == ("REPLAY_REJECTED" if r["scope"] is None else "ACCEPTED") for r in boundaries)
extra = [r for r in core_rows if r["verdict"] in b.DECISIONS
         and (r["population"], r["origin"]) not in b.PACKAGE_C]
assert {r["origin"] for r in extra} == {"G1-P", "G2-P", "G3-R", "G4-R", "G5-R", "G6-R"}
for r in extra:
    assert {i["opcode"] for s in p.SIDES for i in r[s]["instructions"]
            if i["opcode"].startswith("G_AMDGPU_")} == {"G_AMDGPU_SMIN3"}
assert sum(duties[x["id"]] == "PASS" for x in b.OPCODES["cases"]) == batch["observed"]["coreMatched"]
assert sum(duties[x["id"]] == "PASS" for x in b.OPCODES["companions"]) == batch["observed"]["companionsMatched"]
assert [k for k in duties if duties[k] == "FAIL" and not pairs[k]["refusal"]] == batch["missingDecisions"]
assert [k for k in duties if duties[k] == "FAIL" and pairs[k]["refusal"]] == batch["boundaryScopeMismatches"]
misses = [r for r in after if r["population"] in ("opcode-cases", "opcode-companions")
          and duties[r["origin"]] == "FAIL"]
assert all((r["verdict"], r["scope"], r["replay"]) == ("UNSUPPORTED", "ValueSlice", "ACCEPTED")
           for r in misses)
assert Counter(r["expected"] for r in misses) == batch["observed"]["missesByExpectedVerdict"]
assert Counter(r["refusal"] for r in misses if r["refusal"]) == batch["observed"]["missesByRefusal"]
# Identify the operation in the mutant itself. Its partner can use a different opcode.
by_model = defaultdict(list)
for r in misses:
    if r["refusal"]:
        continue
    ops = {i["opcode"] for s in p.SIDES for i in r[s]["instructions"] if i["opcode"].startswith("G_AMDGPU_")}
    op, = [name for name in ops if not families.target_operation(name).lean]
    assert r["firstBlocker"] == f"target-model: {op}: {families.target_operation(op).gap}"
    by_model[op].append(r["origin"])
assert by_model == batch["missingDecisionsByTargetModel"]
blocked = [c["id"] for c in b.OPCODES["cases"] if not c["refusal"]
           and any(not families.target_operation(op["opcode"]).lean for op in c["operations"])]
assert len(blocked) == observed["coreDecisionsBlockedByUnmodeledTarget"]
assert blocked == [name for name in batch["missingDecisions"] if pairs[name] in b.OPCODES["cases"]]
assert sum(all(duties[f"{k}-{s}"] == "PASS" for s in "PRB") for k in core) == batch["observed"]["completeTriplets"]
assert real == batch["realPassProofs"] and len({x["opcode"] for x in cases}) == 16
assert [r["origin"] for r in after if r["population"] in ("opcode-cases", "opcode-companions")
        and (r["population"], r["origin"]) not in b.PACKAGE_C and r["expected"] == "PROVED"
        and r["command"] == ["none", r["stage"]]] == batch["localAddendumFixtures"]["pairs"]

workloads = {"phase27": integer.SETS["amdgpu-legalizer"][2]["legalizer"],
             "phase28": {x["name"] for x in memory.registry()}}
groups = defaultdict(list)
fields = ("VerifyMs", "VerifyPeakKiB", "ReplayMs", "ReplayPeakKiB", "ClaimContractHash")
with (out / "functions-H.tsv").open("w") as stream:
    writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
    writer.writerow(["K", "id", "group", "archive", "expected", "postG", "postClose", "scope",
                     "contract", "replay", "cause", "firstBlocker", "opcodeDuty",
                     "filters", "observationSides", "postGScope", "postGReplay",
                     "postGFirstBlocker", "observationLimit",
                     *(run + field for run in ("postG", "postClose") for field in fields)])
    for k, (x, y) in enumerate(zip(before, after, strict=True)):
        pop = y["population"]
        archived = history[y["origin"], y["function"]] if pop == "history" else "-"
        contract = ("same" if x["contractHash"] == y["contractHash"] else "different") if (
            x["contractHash"] and y["contractHash"]) else "unpaired"
        reason = (y["firstBlocker"] or "-").partition(", unresolved FP")[0]
        prior = (x["firstBlocker"] or "-").partition(", unresolved FP")[0]
        assert (prior == reason) == (x["firstBlocker"] == y["firstBlocker"])
        writer.writerow([k, y["id"], y["group"], archived, y.get("expected") or "-", x["verdict"],
                         y["verdict"], y["scope"] or "-", contract, y["replay"],
                         y.get("undecidedCause", "-"), reason,
                         duties[y["origin"]] if pop in ("opcode-cases", "opcode-companions") else "-",
                         ",".join(y["scopes"]) or "-", sum(bool(y[s]["observations"]) for s in p.SIDES),
                         x["scope"] or "-", x["replay"], prior, limits.get(k, "-"),
                         *(value for row in (x, y) for value in (
                             row["verifyMs"], row["verifyPeakKiB"], row["replayMs"], row["replayPeakKiB"],
                             row["contractHash"] if row["verdict"] in b.DECISIONS else "-"))])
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
        sets.update({s: [i for i in indices if after[i]["group"] == s] for s in p.GROUPS if s != "changed"})
        assert len(changed) + sum(len(sets[s]) for s in p.GROUPS if s != "changed") == len(indices)
        decisions = [i for i in changed if after[i]["verdict"] in b.DECISIONS]
        sets["new"] = [i for i in decisions if before[i]["verdict"] not in b.DECISIONS]
        sets["common"] = [i for i in decisions if before[i]["verdict"] in b.DECISIONS]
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

# Pair the measured rows by key and denominator, independently of their order.
with (out / "metrics-H.tsv").open() as stream:
    metrics = list(csv.DictReader(stream, delimiter="\t"))
axes = record["baselines"]["pairedMetricRowsByAxis"]
paired = [Counter((r["population"], r["by"], r["key"], r["set"], r["n"])
                  for r in metrics if r["run"] == run) for run in ("G", "Close")]
assert paired[0] == paired[1] and set(paired[0].values()) == {1}
assert Counter(key[1] for key in paired[0]) == axes and len(metrics) == 2 * sum(axes.values())
has_trunk = any(run["identity"]["revision"] == record["base"] and run["identity"]["product"] == record["baseProduct"]
                for run in record["measurement"].values())
assert (len(paired[0]) if has_trunk else 0) == record["baselines"]["pairedMetricRowsWithTrunkMeasurement"] == 0

# Count both signs in each printed population fraction, including the two workload views.
totals = {(r["population"], r["run"], r["set"]): r for r in metrics if r["by"] == "all"}
acceptance = (p.HERE / "acceptance.md").read_text().splitlines()
for pop, title in {"llvm": "LLVM", "kernels": "Kernels", "history": "History", "opcode-cases": "Opcode cases",
                   "opcode-companions": "Companions", "opcode-misses": "Misses", "opcode-upstream": "Upstream",
                   "phase27": "Phase 2.7 Legalizer", "phase28": "Phase 2.8 memory"}.items():
    cells = [title]
    for run, subset in [("G", "unfiltered"), ("Close", "unfiltered"), *(("Close", s) for s in p.SCOPES)]:
        r = totals.get((pop, run, subset))
        cells.append(f'{int(r["PROVED"]) + int(r["REFUTED"]):,}/{int(r["n"]):,}' if r else "—")
    assert "| " + " | ".join(cells) + " |" in acceptance, pop
PY
cmp docs/pre-isel/metrics-H.tsv "$out/metrics-H.tsv"
cmp docs/pre-isel/functions-H.tsv "$out/functions-H.tsv"
```

## Compare the two load captures

Set `GMIR_LLC` to the Stage A capture binary. This checks only the two
[reported load changes](limitations.md#failed-regression-and-missing-evidence).
Use the [Phase 2.11 file arguments](../phase28/workloads.py#L106-L118)
and preserve the embedded module when comparing the individual functions.
The check uses no CI job outputs and supplies no verdict or performance result.

```bash
python3.13 -B -S - "$GMIR_LLC" <<'PY'
from pathlib import Path
import json, lzma, subprocess, sys
from docs.gfx1250 import capture
from docs.phase28 import workloads as w

llc = Path(sys.argv[1]).resolve()
docs = Path("docs/pre-isel")
h = json.loads((docs / "results-H.json").read_bytes())
assert w.sha(llc.read_bytes()) == h["compiler"]["llc"]["sha256"]
assert capture.PIN in (llc.parents[1] / "include/llvm/Support/VCSRevision.h").read_text()
check = h["regression"]["localCaptureComparison"]
assert check["preIselFeatures"] == ["+wavefrontsize32"] and check["phase211RecipeFeatures"] == []
with lzma.open(docs / "captures.json.xz") as stream:
    frozen = json.load(stream)
out = Path(".build/phase25/H/loads")
count = 0
for row in h["regression"]["unexplained"]:
    name = row["function"]
    job, = [r for r in w.registry() if r["name"] == row["phase211Job"].rsplit("-", 1)[0]]
    src = out / job["source"]
    src.parent.mkdir(parents=True, exist_ok=True)
    src.write_bytes(frozen["sources"][job["source"]].encode())
    assert w.sha(src.read_bytes()) == job["capture"]["source"] == row["sourceSHA256"]
    rec, = [r for r in frozen["records"] if r["path"] == job["source"] and r["stage"] == "legalizer"]
    for side, mode in (("before", "none"), ("after", "legalizer")):
        dest = out / f'{row["K"]}.{side}.mir'
        subprocess.run([llc, *w.TARGET, "-global-isel-abort=0", "-run-pass=" + mode, src, "-o", dest], check=True)
        old, a = w.functions(rec[side]["text"])
        new, b = w.functions(dest.read_text())
        assert list(a).index(name) == list(b).index(name) == row["captureIndex"]
        assert w.sha((old + a[name]).encode()) == row["preIselInputSHA256"][side]
        assert a[name] == b[name] and w.sha(b[name].encode()) == row["machineFunctionSHA256"][side]
        capture.verify(llc, w.TARGET, (new + b[name]).encode())
        assert all(f"define void @{name}() #0 {{" in head for head in (old, new))
        changes = [(x, y) for x, y in zip(old.splitlines(), new.splitlines(), strict=True) if x != y]
        assert changes == [
            ("  ; ModuleID = '<stdin>'", f"  ; ModuleID = '{src}'"),
            ('  source_filename = "<stdin>"', f'  source_filename = "{src}"'),
            ('  attributes #0 = { "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }',
             '  attributes #0 = { "target-cpu"="gfx1250" }')]
        print(row["K"], side, changes[-1])
        count += 1
assert count == check["matchedMachineFunctions"] == check["differentHeaders"] == 4
PY
```

## Reproduce the addendum pass inputs

Set `GMIR_LLC` to the capture binary identified by `compiler.llc` in the
[ledger](results-H.json). This recipe uses [capture.py](../gfx1250/capture.py)
to generate the 12 addendum pairs with real passes, check MachineVerifier
and trace target results to physical outputs. It writes only local fixtures.
The CI build of LLVM has a different binary digest. This check cannot establish
CI recapture, a proof, a counterexample or strict replay.

```bash
set -eu
python3.13 -B -S - "$GMIR_LLC" <<'PY'
from pathlib import Path
import json, sys
from docs.gfx1250 import capture

llc = Path(sys.argv[1]).resolve()
report = json.loads(Path("docs/pre-isel/results-H.json").read_bytes())
fixtures = report["expandedOpcodeBatch"]["localAddendumFixtures"]
source = Path(fixtures["source"])
assert capture.sha(source.read_bytes()) == report["files"][str(source)]
ledger = json.loads(source.read_bytes())
compiler = ledger["compiler"]["llc"]
assert compiler == report["compiler"]["llc"]
assert capture.sha(llc.read_bytes()) == compiler["sha256"]
header = llc.parents[1] / "include/llvm/Support/VCSRevision.h"
assert capture.sha(header.read_bytes()) == compiler["vcsHeaderSHA256"]
assert ledger["llvm"] == capture.PIN and capture.PIN in header.read_text()
out = Path(".build/phase25/H/addendum")
out.mkdir(parents=True, exist_ok=True)
generated = []
for case in ledger["cases"] + ledger["companions"]:
    if case["expected"] != "PROVED" or not case["id"].startswith(("G", "H", "I", "J", "wide")):
        continue
    left, right = (ledger["snapshots"][case[s]] for s in ("before", "after"))
    if right["runPass"] == "none":
        continue
    assert left["runPass"] == "none" and right["runPass"] == case["stage"]
    assert left["input"] == right["input"] and left["target"] == right["target"]
    for side, recipe in (("before", left), ("after", right)):
        data = capture.capture(llc, recipe)
        assert capture.sha(data) == recipe["sha256"] == recipe["repeatSHA256"]
        assert capture.representation(data) == recipe["representation"]
        facts = capture.observed(capture.bodies(data)[case["function"]])
        assert facts["observations"] == case["observations"]
        if side == "before":
            assert case["opcode"] not in {op["opcode"] for op in facts["operations"]}
        else:
            assert facts["operations"] == case["operations"]
            assert all(op["observedResults"] for op in facts["operations"])
        (out / (case[side] + ".mir")).write_bytes(data)
        print(case["id"], side, capture.sha(data))
    generated.append(case["id"])
assert generated == fixtures["pairs"]
assert 2 * len(generated) == fixtures["verifiedEndpointsMatchingFrozenSHA256"]
PY
```
