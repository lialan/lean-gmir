"""Paired AArch64 regression measurements on the historical corpus."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import subprocess
from math import isfinite
from pathlib import Path
import random
import re
from statistics import mean
import time

from applications import BASELINE, digest
from catalog import PIN, TOOL, pinned
from coverage_report import OUT
from ordinary_check import check
from paired import interval
from worker import ROOT, canonical, load, require
from girs import emit, measure, targets


ARMS = ("off", "historical", "pilot")
SHIFT_FILE = "discovery/automotive-bitcount/bstr_i.ll"
SHIFT_RULE = "synth_shl_a7bba6d0_1u"
PRE_STATE = "3b7fb7ff6691604670e02dcfe2b210e346e0c57b86cfb527b375799faf10da8c"


def check_shift(before, after, fingerprint):
    require(sha256(before.encode()).hexdigest() == fingerprint, "changed shift pre-state")
    source = ("  %12:_(i64) = nneg G_ZEXT %10:_(i32)\n"
              "  %16:_(i64) = nuw G_SHL %15:_, %12:_(i64)\n")
    target = "  %16:_(i64) = G_SHL %15:_, %10:_(i32)\n"
    require(before.count(source) == 1 and before.replace(source, target) == after,
            "unexpected AArch64 pass effect")


def disabled_records(profile):
    db = pinned(TOOL/"rules.json")
    variants = {r["id"]:r for r in emit.candidates(db)}
    order = profile["baseline"]["order"]
    names = [n for i in order for n in emit.record_names(variants[i])]
    require(len(names) == len(set(names)) == profile["emitted_records"] == 33
            and SHIFT_RULE in order and SHIFT_RULE in names, "wrong AArch64 group")
    return [n for n in names if n != SHIFT_RULE]


def check_trace(trace, log, shift):
    tag = " GISynthAArch64Combiner (gisynth-aarch64-combiner) ***:\n"
    first = "# *** IR Dump Before" + tag
    last = "# *** IR Dump After" + tag
    body = r"(# Machine code for function .*?^# End machine code for function [^\n]+\.\n)\n"
    pattern = re.escape(first) + body + "(.*?)" + re.escape(last) + body
    changes = 0

    def check(match):
        nonlocal changes
        before, messages, after = match.groups()
        if before != after:
            require(shift, "unexpected pass effect")
            check_shift(before, after, PRE_STATE)
            changes += 1
        return messages

    remaining, count = re.subn(pattern, check, trace, flags=re.M|re.S)
    require(remaining == log and count > 0 and changes == int(shift), "incomplete pass trace")
    return count


def observe(root, target, files, disabled):
    proof = ROOT/"integration/AArch64.lean"
    subprocess.run(["lake","env","lean",proof], cwd=ROOT, check=True, timeout=90)
    flags = ["-print-before=gisynth-aarch64-combiner", "-print-after=gisynth-aarch64-combiner"]
    traces = {}
    for name in files:
        traces[name] = {}
        for arm in ARMS[1:]:
            cmd = [BASELINE, *target.ll_flags, "-verify-machineinstrs",
                   *measure.synth_flags(target, disabled[arm]), root/name, "-o", "-"]
            clean = subprocess.run(cmd, capture_output=True, check=True, timeout=30)
            traced = subprocess.run([cmd[0], *flags, *cmd[1:]], capture_output=True, check=True, timeout=30)
            require(clean.stdout == traced.stdout, "changed traced assembly")
            count = check_trace(traced.stderr.decode(), clean.stderr.decode(), name == SHIFT_FILE)
            traces[name][arm] = dict(functions=count, trace=sha256(traced.stderr).hexdigest(),
                                     assembly=sha256(clean.stdout).hexdigest())
        a, b = traces[name].values()
        require(a["functions"] == b["functions"] and a["assembly"] == b["assembly"],
                "different pilot output " + name)
    return dict(file=SHIFT_FILE, rule=SHIFT_RULE, before=PRE_STATE, proof=digest(proof), traces=traces)


def compile_metrics(result):
    return {k:v for k,v in result.items() if k not in ("seconds","user","metric_user")}


def inputs(root, manifest):
    files = manifest["files"]
    require(len(files) == len(set(files.values())) == 33, "missing or duplicated input")
    families = {}
    for name, fingerprint in files.items():
        role, project, unit = Path(name).parts
        require(role in ("discovery", "validation", "heldout") and
                families.setdefault(project, role) == role, "split leakage")
        require(digest(root/name) == fingerprint, "changed input " + name)
    require(Counter(families.values()) == dict(discovery=3, validation=3, heldout=3),
            "missing family")
    return files


def compare(off, on, allowed):
    for result in (off, on):
        require(type(result["rc"]) is int and result["rc"] == 0 and
                all(type(result.get(k)) in (int,float) and isfinite(result[k]) and result[k] > 0
                    for k in ("seconds","user","metric_user")) and
                all(type(result[k]) is int and result[k] >= 0 for k in ("insns","code_bytes")),
                "incomplete compilation")
        for key in ("matched","passed"):
            counts = result.get(key, {})
            require(type(counts) is dict and (not counts if result is off else counts.keys() <= allowed)
                    and all(type(n) is int and n > 0 for n in counts.values()), "invalid rule counts")
    require(off["fallback"] == on["fallback"], "changed fallback")
    require(all(0 < n <= on.get("matched", {}).get(k, 0)
                for k,n in on.get("passed", {}).items()), "invalid firing count")
    return {k:on[k] - off[k] for k in ("insns", "code_bytes")}


def schedule(files, repetitions, seed):
    rng = random.Random(seed)
    for i in range(repetitions):
        for name in rng.sample(sorted(files), len(files)):
            yield i, name, rng.sample(ARMS, len(ARMS))


def summarize(samples, files, repetitions, allowed, seed):
    deltas, observations = {}, {}
    for sample, expected in zip(samples, schedule(files, repetitions, seed), strict=True):
        name = sample["file"]
        require(canonical([sample["pair"],name,sample["order"]]) == canonical(expected)
                and set(sample["runs"]) == set(expected[2]), "changed compiler schedule")
        pair = sample["runs"]
        deltas[name] = {}
        for arm in ARMS[1:]:
            rules = allowed if arm == "historical" else {SHIFT_RULE}
            delta = compare(pair["off"], pair[arm], rules)
            require(pair[arm].get("passed", {}) == ({SHIFT_RULE:1} if name == SHIFT_FILE else {}),
                    "unexpected guard passes")
            require(all(v <= 0 for v in delta.values()), "per-file regression " + name)
            deltas[name][arm] = delta
        for key, value in deltas[name]["pilot"].items():
            require(value <= deltas[name]["historical"][key], "lost historical improvement " + name)
        state = canonical([compile_metrics(pair[arm]) for arm in ARMS])
        require(observations.setdefault(name, state) == state, "unstable output " + name)
    require(SHIFT_FILE in deltas, "inactive combiner")
    return deltas


def timing(samples, confidence, seed, metric="seconds"):
    # Each family gets one vote, regardless of the number of translation units.
    groups = {}
    for row in samples:
        role, project, _ = Path(row["file"]).parts
        group = groups.setdefault(role, {arm:defaultdict(list) for arm in ARMS[1:]})
        runs = row["runs"]
        for arm, families in group.items():
            families[project].append(runs[arm][metric] - runs["off"][metric])
    result = {}
    for role, arms in groups.items():
        result[role] = {}
        for arm, families in arms.items():
            deltas = {k:mean(families[k]) for k in sorted(families)}
            values = list(deltas.values())
            result[role][arm] = dict(families=deltas, mean=mean(values),
                                     interval=interval(values, confidence, seed))
    return result


def run(root, recheck=False):
    path = OUT/"mibench-results.json"
    if not recheck:
        path.unlink(missing_ok=True)
    manifest = load(ROOT/"integration/mibench.json")
    files = inputs(root, manifest)
    policy = load(ROOT/"integration/policy.json")["comparison"]
    check()
    profile = pinned(TOOL/"targets/AArch64.json")
    allowed = set(profile["baseline"]["order"])
    disabled = dict(off=[], historical=[], pilot=disabled_records(profile))
    compiler = digest(BASELINE)
    target = targets.get("AArch64")
    target.measure_code_bytes = True
    seed = policy["seeds"][0]
    repetitions = policy["minimumPairs"]
    if recheck:
        samples = load(path)["samples"]
    else:
        samples = []
        for i, name, order in schedule(files, repetitions, seed):
            pair = {}
            for arm in order:
                start = time.monotonic()
                result = measure.compile_ll(str(BASELINE), target, str(root/name),
                                            synth=arm != "off", disabled=disabled[arm])
                pair[arm] = dict(result, seconds=time.monotonic()-start)
            samples.append(dict(file=name, pair=i, order=order, runs=pair))
    deltas = summarize(samples, files, repetitions, allowed, seed)
    if recheck:
        # All repetitions already agree. Recompile all arms once per file.
        for sample in samples[:len(files)]:
            for arm, saved in sample["runs"].items():
                fresh = measure.compile_ll(str(BASELINE), target, str(root/sample["file"]),
                                           synth=arm != "off", disabled=disabled[arm])
                require(canonical(compile_metrics(fresh)) == canonical(compile_metrics(saved)),
                        "changed compilation " + sample["file"])
    shift = observe(root, target, files, disabled)
    require(compiler == digest(BASELINE) and files == inputs(root, manifest), "changed workload")
    report = dict(scope="AArch64 historical and shift-only research pilot", seed=seed, pin=PIN, binary=compiler,
                  inventory=digest(OUT/"inventory.json"), manifest=manifest,
                  flags=target.ll_flags + ["-verify-machineinstrs"],
                  enabled={a:measure.synth_flags(target, disabled[a]) for a in ARMS[1:]},
                  selection=profile["baseline"],
                  samples=samples, deltas=deltas, shift=shift, confidence=policy["confidence"],
                  pairedSeconds=timing(samples, policy["confidence"], seed),
                  pairedAssemblyCPUSeconds=timing(samples, policy["confidence"], seed, "user"),
                  pairedObjectCPUSeconds=timing(samples, policy["confidence"], seed, "metric_user"))
    if recheck:
        require(path.read_bytes() == canonical(report), "changed MiBench report")
    else:
        path.write_bytes(canonical(report))
    print(len(samples), "triples,", sum(t["pilot"]["functions"] for t in shift["traces"].values()),
          "machine functions per enabled arm")
    for role in ("discovery","validation","heldout"):
        for arm in ARMS[1:]:
            rows = [v[arm] for k,v in deltas.items() if k.startswith(role+"/")]
            stats = report["pairedSeconds"][role][arm]
            print(role, arm, len(rows), "files,", sum(r["insns"] for r in rows), "instructions,",
                  sum(r["code_bytes"] for r in rows), "bytes delta,", stats["mean"], "seconds delta,", stats["interval"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    run(args.root.resolve(), args.check)
