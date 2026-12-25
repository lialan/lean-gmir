"""CI collection, immutable evidence reading and reconciliation of Pre-ISel verification."""
from collections import Counter
import json
import os
from pathlib import Path
import sys

import preisel as bench
from preisel import HERE, ROOT, SIDES, sha
import families
import diagnosis
from region_core import schema

sys.path.insert(0, str(ROOT / "tests"))
import verdicts

DECISIONS = ("PROVED", "REFUTED")
OPTIONS = ["--forward", "--semantic-profile", "gmir-v1", "--kernel-only", "--no-cache"]
SHARDS = 16

# Read the same frozen ledger as the input inventory. These obligations are
# applied only to the output of the normal benchmark and strict replay.
OPCODES = json.loads((bench.capture.DOCS / "cases.json").read_bytes())
PACKAGE_C = {("opcode-" + group, pair["id"]): pair
             for group, prefixes in (("cases", ("C", "D", "E")), ("companions", ("shift",)))
             for pair in OPCODES[group] if pair["id"].startswith(prefixes)}


def save(path, data):
    path.write_text(json.dumps(data, indent=1, sort_keys=True) + "\n")


def partition(rows, part):
    if not 0 <= part < SHARDS:
        raise ValueError("invalid partition")
    return {str(k): rows[k] for k in range(part, len(rows), SHARDS)}


def produce(folder, part):
    """One process per function. Neither costs nor answers are apportioned across a module."""
    ledger, rows = bench.load()
    subset = partition(rows, part)
    toolchain = bench.capture.toolchain(os.environ["GMIR_LLC"], os.environ["GMIR_IR_TOOLS"])
    raw, inputs = folder / "raw", folder / "inputs"
    raw.mkdir(parents=True)
    inputs.mkdir()
    current = bench.product()
    save(folder / "identity.json", dict(revision=os.environ.get("GITHUB_SHA"), run=os.environ.get("GITHUB_RUN_ID"),
                                       product=current, baseline=current == ledger["product"], tools=toolchain))
    jobs = {}
    captures = bench.unpack(HERE / "captures.json.xz")
    for k, (meta, name, texts) in enumerate(bench.pairs(captures)):
        key = str(k)
        if key not in subset:
            continue
        row = subset[key]
        if (meta["source"] != row["source"] or name != row["function"] or meta["stage"] != row["stage"]
                or [sha(t.encode()) if t else None for t in texts] != row["inputSHA256"]):
            raise ValueError("unbound inputs for " + row["id"])
        paths = [f"{key}.{side}.mir" for side in SIDES]
        for path, text in zip(paths, texts, strict=True):
            (inputs / path).write_text(text)
        jobs[key] = dict(command=["diff", *paths, *OPTIONS])
    if jobs.keys() != subset.keys():
        raise ValueError("missing inputs")
    save(inputs / "jobs.json", jobs)
    commands = verdicts.plan(jobs, inputs, True)
    for name, command in commands.items():
        command["argv"] = ["/usr/bin/time", "-q", "-f", "%e %M", "-o", str(raw / (name + ".cost")), *command["argv"]]
    env = dict(os.environ, GMIR_COMPOSERS="1")
    for key in ("GMIR_TEST_LIBRARY_CACHE", "GMIR_TEST_LIBRARY_CACHE_REPLAY", "GMIR_CACHE", "GMIR_CHUNK_CACHE"):
        env.pop(key, None)
    verdicts.capture_commands(ROOT, commands, raw, 2, env)


def validate_claim(row, result, where):
    """Additional contract checks after verdicts.faults binds the two files, report and replay."""
    status = result["status"]
    claim = result.get("function") or {}
    if (row["group"] in ("invalid", "noncomparable") or "ordered effect" in row["exclusions"]
            or result["scope"] != "Function" or claim["status"] != status or not claim["theorem"]
            or result["direction"] != "new_refines_old"):
        raise ValueError("unexpected function claim")
    entry, = verdicts.load(where / "out/run.json")["manifests"]
    contract = verdicts.load(where / "out" / entry["path"] / "contract.json")
    schema.check(contract, "ComparisonContract/v3")
    if (verdicts.digest(contract) != result["contractHash"] or contract["direction"] != result["direction"]
            or contract["semanticProfile"] not in ("gmir-v1", "gmir-v1+sequential-memory-v3")
            or contract["entryPolicy"] != "gmir-entry-v2" or contract["executionScope"] != "single-wave"):
        raise ValueError("unexpected comparison contract")
    pair = PACKAGE_C.get((row["population"], row["origin"]))
    if pair:
        from region_program import REFUTATION, RESTRICTED
        if (contract["semanticProfile"] != "gmir-v1" or result["assumptions"] != ["entry:gmir-entry-v2"]
                or claim["theorem"] != (RESTRICTED if status == "PROVED" else REFUTATION)):
            raise ValueError("unexpected target function proposition")
    for key, side, endpoint in (("old", "before", "source"), ("new", "after", "target")):
        machine = contract["machines"][key]
        if contract[endpoint]["representation"]["stage"] != row[side]["representation"]:
            raise ValueError("unexpected representation")
        if row["population"] != "history" and (machine["targetId"] != "amdgcn-amd-amdhsa/gfx1250"
                or machine["waveSize"] != 32 or machine["modelPin"] != bench.capture.PIN):
            raise ValueError("unexpected target")
        if pair:
            instructions = row[side]["instructions"]
            ops = {i["opcode"] for i in instructions if i["opcode"].startswith("G_AMDGPU_")}
            models = [families.dependency("amdgpu-gmir-v1", ops)] if ops else []
            live = [(i["inputs"][0], i["outputs"][0].replace("s", "i")) for i in instructions
                    if i["opcode"] == "COPY" and i["inputs"][0].startswith("$")]
            if (contract[endpoint]["semanticExtensions"] != models
                    or [(x["location"], x["type"]) for x in contract["entry"]["inputs"]] != live
                    or [obs[key]["loc"] for obs in contract["observations"]] != pair["observations"]):
                raise ValueError("unexpected target semantics, live-ins or observations")
    if contract.get("memory", {}).get("accesses", "none") != "none" and (
            contract["memory"]["interference"] != "no-other-agent"
            or "memory-interference:no-other-agent" not in result["assumptions"]):
        raise ValueError("missing sequential interference assumption")


def result_of(row, where, inputs):
    done = verdicts.finished(where)
    replay = verdicts.finished(where.with_name(where.name + ".replay"))
    answer = verdicts.answered("diff", done, where, [])
    faults = verdicts.faults("diff", where, answer, replay, inputs)
    if faults:
        raise ValueError(", ".join(faults))
    replayed = verdicts.last(replay)
    if replay.returncode and (replay.returncode != 1 or replayed.get("diagnostic") != "REPLAY_REJECTED"):
        raise ValueError("unexpected replay failure")
    if done.returncode:
        if (done.returncode not in (2, 3) or answer.get("status") != {2: "INVALID_INPUT", 3: "UNSUPPORTED"}[done.returncode]
                or not answer.get("reason") or answer.get("functions")):
            raise ValueError(f"diff exit {done.returncode}: " + (done.stderr or done.stdout)[:500])
        if replayed.get("diagnostic") != "REPLAY_REJECTED" or not replay.returncode:
            raise ValueError("accepted replay of rejected input")
        result = answer
    else:
        if set(answer["functions"]) != {row["function"]}:
            raise ValueError("wrong function table")
        result = answer["functions"][row["function"]]
    status = result["status"]
    if status in DECISIONS:
        validate_claim(row, result, where)
    elif status not in ("UNKNOWN", "UNSUPPORTED", "INVALID_INPUT", "NO_COMPARABLE_GMIR",
                        "NO_GMIR_CHANGE", "REGIONS_PROVED", "REGIONS_REFUTED"):
        raise ValueError("unexpected verdict " + status)
    reason = result.get("reason") or (result.get("function") or {}).get("reason")
    if not reason and result.get("gaps"):
        reason = result["gaps"][0]["name"]
    if not reason and status not in DECISIONS:
        reason = {"NO_GMIR_CHANGE": "no GMIR change", "NO_COMPARABLE_GMIR": "no comparable GMIR",
                  "REGIONS_PROVED": "no function composition", "REGIONS_REFUTED": "no reachable function witness"}.get(status)
        if not reason:
            raise ValueError("missing blocking reason")
    return dict(verdict=status, scope=result.get("scope"), firstBlocker=None if status in DECISIONS else reason,
                diagnostic=reason or result.get("basis"), assumptions=result.get("assumptions", []),
                contractHash=result.get("contractHash"), direction=result.get("direction"),
                replay=replayed.get("status") or replayed.get("diagnostic"), replayReason=replayed.get("reason"),
                replayExit=replay.returncode, exit=done.returncode)


def read(folder, part):
    _, rows = bench.load()
    raw, inputs = folder / "raw", folder / "inputs"
    output = {}
    for key, row in partition(rows, part).items():
        measured = dict(id=row["id"], evidence=f"{part}/raw/{key}")
        try:
            for suffix, prefix in (("", "verify"), (".replay", "replay")):
                elapsed, peak = (raw / (key + suffix + ".cost")).read_text().split()
                measured[prefix + "Ms"] = round(float(elapsed) * 1000)
                measured[prefix + "PeakKiB"] = int(peak)
                if measured[prefix + "Ms"] < 0 or int(peak) <= 0:
                    raise ValueError("invalid resource measurement")
            texts = [(inputs / f"{key}.{s}.mir").read_bytes() for s in SIDES]
            if [sha(t) if t else None for t in texts] != row["inputSHA256"]:
                raise ValueError("input changed")
            measured.update(result_of(row, raw / key, texts))
        except (OSError, ValueError, TypeError, KeyError, IndexError, AttributeError) as exc:
            measured.update(verdict="TOOL_ERROR", firstBlocker=str(exc), diagnostic=type(exc).__name__)
        output[key] = measured
    save(folder / f"part-{part}.json", dict(identity=verdicts.load(folder / "identity.json"), results=output))


def summarize(rows, denominators):
    summary = {}
    for pop, expected in denominators.items():
        members = [r for r in rows if r["population"] in (("llvm", "kernels") if pop == "gfx1250" else (pop,))]
        changed = [r for r in members if r["group"] == "changed"]
        table = dict(groups={g: Counter(r["verdict"] for r in members if r["group"] == g) for g in bench.GROUPS})
        for key in ("unfiltered", *bench.SCOPES):
            counted = [r for r in changed if key == "unfiltered" or key in r["scopes"]]
            if len(counted) != expected[key]:
                raise ValueError("denominator changed")
            n = sum(r["verdict"] in DECISIONS and r["scope"] == "Function" and r["replay"] == "ACCEPTED"
                    and not r.get("expectationError")
                    for r in counted)
            table[key] = dict(decisions=n, denominator=len(counted), rate=n / len(counted) if counted else None)
        summary[pop] = table
    return summary


def exact_fp_cause(row):
    """Classify a missing function decision by the first recorded obstacle.

    This runs after evidence validation. A tool failure stays a failure of
    collection even when its diagnostic mentions a floating-point operation.
    """
    if row["group"] != "changed" or "exact-fp" not in row["scopes"] or row["verdict"] in DECISIONS:
        return None
    status, why = row["verdict"], str(row["firstBlocker"]).lower()
    if status in ("TOOL_ERROR", "REGIONS_PROVED", "REGIONS_REFUTED", "NO_COMPARABLE_GMIR", "NO_GMIR_CHANGE"):
        return "composition"
    if "no precision contract" in why:
        return "semantics"
    if any(tag in why for tag in ("fp-format", "inconsistent type", "without a format", "fp-bitcast", "register-view")):
        return "format"
    if any(tag in why for tag in ("fp-environment", "fp-strict", "fp-rounding", "fp-flags", "denormal", "strictfp")):
        return "environment"
    if any(tag in why for tag in ("composition", "interface", "try-other-cut", "entry", "observable", "control flow",
                                  "terminator", "block mismatch", "live-in", "live-out", "capture", "contract mismatch",
                                  "local-counterexample", "no changed region")):
        return "composition"
    if any(tag in why for tag in ("unmodeled", "fp-boundary", "fp-operand", "fp-approximate", "opcode", "unsupported effect")):
        return "semantics"
    if status == "UNKNOWN" or any(tag in why for tag in ("need-stronger-fact", "nondeterministic-value", "proof",
                                                         "solver", "counterexample", "witness", "timeout")):
        return "proof search"
    return "semantics"


def package_c(rows):
    """Count complete triplets separately from observable pass-generated proofs."""
    core, passes, failures = Counter(), {}, {}
    matched = set()
    for row in rows:
        key = row["population"], row["origin"]
        if key not in PACKAGE_C:
            continue
        pair = PACKAGE_C[key]
        name, expected = pair["id"], pair["expected"]
        error = None
        if row.get("exit") != 0 or row["direction"] != "new_refines_old" or row["verdict"] != expected:
            error = f'expected function result {expected}, got {row["verdict"]}'
        elif pair["refusal"]:
            refusal = pair["refusal"]
            reason = "unsupported operand shape" if "LLT" in refusal else {
                "target": "capability unavailable", "implicit operand": "operand or effect", "flags": "flag"}[refusal]
            if row["scope"] is not None or reason not in str(row["firstBlocker"]):
                error = f'expected rejection for {refusal}, got {row["firstBlocker"]}'
        elif row["scope"] != "Function" or row["replayExit"] or row["replay"] != "ACCEPTED":
            error = "missing strict replay of function claim"
        if error:
            failures[name] = row["expectationError"] = error
            continue
        matched.add(name)
        if row["population"] == "opcode-cases":
            core[expected] += 1
        if expected == "PROVED" and row["command"] == ["none", row["stage"]]:
            passes.setdefault(pair["opcode"], []).append(row["id"])
    complete = sorted(name[:-2] for group, name in PACKAGE_C if group == "opcode-cases" and name.endswith("-P")
                      and all(name[:-1] + kind in matched for kind in "PRB"))
    missing = sorted({name for _, name in PACKAGE_C} - matched - failures.keys())
    ok = (not missing and not failures and len(complete) == 12 and len(passes) == 8
          and core == dict(PROVED=12, REFUTED=12, UNSUPPORTED=12))
    return dict(state="PASS" if ok else "FAIL", core=core, combinations=complete, realPasses=passes,
                failures=failures, missing=missing)


def merge(folder):
    ledger, rows = bench.load()
    identity = None
    for part in range(SHARDS):
        data = verdicts.load(folder / f"part-{part}.json")
        if not data or not data["identity"] or identity and identity != data["identity"]:
            raise ValueError(f"missing partition or inconsistent product {part}")
        identity = data["identity"]
        subset = partition(rows, part)
        if subset.keys() != data["results"].keys():
            raise ValueError(f"incomplete partition {part}")
        for key, row in subset.items():
            result = data["results"][key]
            if result["id"] != row["id"]:
                raise ValueError(f"wrong row {key}")
            row.update(result)
            if reason := diagnosis.cause(row):
                row["undecidedCause"] = reason
            for side in SIDES:
                if row[side]:
                    row[side] = diagnosis.ordered_accesses(row[side])
            if cause := exact_fp_cause(row):
                row["exactFPCause"] = cause
            if row["verdict"] in DECISIONS and row.get("expected") not in (None, row["verdict"]):
                row["expectationError"] = f'expected {row["expected"]}, got {row["verdict"]}'
    package = package_c(rows)
    with (folder / "functions.jsonl").open("w") as stream:
        for row in rows:
            print(json.dumps(row, separators=(",", ":")), file=stream)
    retained = ledger["retained"]
    regressions = {r["id"]: dict(expected=retained[r["id"]], actual=r["verdict"],
                                 reason=r.get("expectationError") or r["firstBlocker"])
                   for r in rows if r["id"] in retained and (r["verdict"] != retained[r["id"]]
                   or r.get("scope") != "Function" or r.get("replay") != "ACCEPTED")}
    save(folder / "summary.json", dict(identity=identity, stageBase=ledger["stageBase"],
                                       populations=summarize(rows, ledger["denominators"]),
                                       retainedRegressions=regressions, packageC=package))
    errors = [r["id"] for r in rows if r["verdict"] == "TOOL_ERROR"]
    conflicts = [r["id"] for r in rows if r.get("expectationError")]
    if errors or conflicts or regressions or package["state"] != "PASS":
        raise SystemExit(f"{len(errors)} tool or evidence failures: {errors[:10]}, "
                         f"{len(conflicts)} conflicting decisions: {conflicts[:10]}, "
                         f"{len(regressions)} retained regressions: {list(regressions)}, "
                         f"package C {package['state']}")


if __name__ == "__main__":
    action, directory, *args = sys.argv[1:]
    if action == "merge":
        merge(Path(directory))
    else:
        {"produce": produce, "read": read}[action](Path(directory).resolve(), int(args[0]))
