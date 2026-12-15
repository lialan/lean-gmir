"""Paired AArch64 regression measurements on the historical corpus."""
import argparse
from collections import Counter
from hashlib import sha256
import subprocess
from math import isfinite
from pathlib import Path
import random
import time

from applications import BASELINE, digest
from catalog import PIN, TOOL, pinned
from coverage_report import OUT
from ordinary_check import check
from worker import ROOT, canonical, load, require
from girs import measure, targets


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


def shift_instance(root, target, samples):
    hits = [(s["file"],s["runs"]["historical"]["passed"]) for s in samples
            if s["runs"]["historical"].get("passed")]
    require(hits == [(SHIFT_FILE, {SHIFT_RULE:1})] * (len(samples)//33), "unexpected guard passes")
    proof = ROOT/"integration/AArch64.lean"
    subprocess.run(["lake","env","lean",proof], cwd=ROOT, check=True, timeout=90)
    cmd = [BASELINE, *target.ll_flags, "-verify-machineinstrs", *measure.synth_flags(target),
           root/SHIFT_FILE, "-o", "-"]
    flags = ["-print-before=gisynth-aarch64-combiner", "-print-after=gisynth-aarch64-combiner"]
    clean = subprocess.run(cmd, capture_output=True, check=True, timeout=30)
    traced = subprocess.run([cmd[0], *flags, *cmd[1:]], capture_output=True, check=True, timeout=30)
    log = f"gisel-synth: matched: {SHIFT_RULE}\ngisel-synth: guard passed: {SHIFT_RULE}\n"
    require(clean.stderr.decode() == log and clean.stdout == traced.stdout, "changed shift compilation")
    tag = " GISynthAArch64Combiner (gisynth-aarch64-combiner) ***:\n"
    first = "# *** IR Dump Before" + tag
    last = "\n" + log + "# *** IR Dump After" + tag
    trace = traced.stderr.decode()
    require(trace.startswith(first) and trace.endswith("\n\n"), "incomplete shift trace")
    before, after = trace[len(first):-1].split(last)
    check_shift(before, after, PRE_STATE)
    return dict(file=SHIFT_FILE, rule=SHIFT_RULE, before=PRE_STATE, proof=digest(proof),
                trace=sha256(traced.stderr).hexdigest(), assembly=sha256(clean.stdout).hexdigest())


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


def compare(pair, allowed):
    off, on = pair["off"], pair["historical"]
    for result in (off, on):
        require(type(result["rc"]) is int and result["rc"] == 0 and
                type(result["seconds"]) in (int,float) and
                isfinite(result["seconds"]) and result["seconds"] > 0 and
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
            yield i, name, rng.sample(["off","historical"], 2)


def summarize(samples, files, repetitions, allowed, seed):
    deltas, observations, firings = {}, {}, Counter()
    for sample, expected in zip(samples, schedule(files, repetitions, seed), strict=True):
        name = sample["file"]
        require(canonical([sample["pair"],name,sample["order"]]) == canonical(expected)
                and set(sample["runs"]) == set(expected[2]), "changed compiler schedule")
        pair = sample["runs"]
        deltas[name] = compare(pair, allowed)
        state = [compile_metrics(pair[arm]) for arm in ("off","historical")]
        require(observations.setdefault(name, state) == state, "unstable output " + name)
        if sample["pair"] == 0:
            firings.update(pair["historical"].get("passed", {}))
    require(firings, "missing run or inactive combiner")
    return deltas, firings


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
                                            synth=arm == "historical")
                pair[arm] = dict(result, seconds=time.monotonic()-start)
            samples.append(dict(file=name, pair=i, order=order, runs=pair))
    deltas, firings = summarize(samples, files, repetitions, allowed, seed)
    if recheck:
        # All repetitions already agree. Recompile both arms once per file.
        for sample in samples[:len(files)]:
            for arm, saved in sample["runs"].items():
                fresh = measure.compile_ll(str(BASELINE), target, str(root/sample["file"]),
                                           synth=arm == "historical")
                require(canonical(compile_metrics(fresh)) == canonical(compile_metrics(saved)),
                        "changed compilation " + sample["file"])
    shift = shift_instance(root, target, samples)
    require(compiler == digest(BASELINE) and files == inputs(root, manifest), "changed workload")
    report = dict(scope="historical AArch64 replay only", seed=seed, pin=PIN, binary=compiler,
                  inventory=digest(OUT/"inventory.json"), manifest=manifest,
                  flags=target.ll_flags + ["-verify-machineinstrs"],
                  enabled=measure.synth_flags(target), selection=profile["baseline"],
                  samples=samples, deltas=deltas, guardPasses=dict(firings), shift=shift)
    if recheck:
        require(path.read_bytes() == canonical(report), "changed MiBench report")
    else:
        path.write_bytes(canonical(report))
    print(len(samples), "pairs,", sum(firings.values()), "guard passes per repetition")
    for role in ("discovery","validation","heldout"):
        rows = [v for k,v in deltas.items() if k.startswith(role+"/")]
        print(role, len(rows), "files,", sum(r["insns"] for r in rows), "instructions,",
              sum(r["code_bytes"] for r in rows), "bytes delta")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    run(args.root.resolve(), args.check)
