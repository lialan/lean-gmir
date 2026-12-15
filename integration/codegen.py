"""Paired final-code controls for the two AMDGPU experiments."""
import random
import re
from statistics import mean
import subprocess
import time

from applications import BASELINE, LLC, OUT, ROOT, digest
from catalog import JOINT, XOR
from instances import check_instances
from paired import interval
from pilot import MANIFEST
from worker import canonical, load, require

CASES = {"xor":[XOR], "joint":[JOINT], "overlap":[], "unstable":[]}
ARMS = ["off","historical","pilot"]
RESULTS = ROOT / ".build/codegen"


def command(source, arm, asm):
    enabled = ["-amdgpu-gisel-synth-combines", "-gisel-synth-joint-combines"]
    binary = BASELINE if arm == "historical" else LLC
    return [str(binary), "-mcpu=gfx1100", "-global-isel", "-global-isel-abort=1",
           "-verify-machineinstrs", "-show-mc-encoding", "-debug-only=gisel-synth,gisel-synth-joint",
           *([] if arm == "off" else enabled), str(source), "-o", str(asm)]


def replay_output(cmd, asm, log):
    # Compile to stdout to keep the original measurement files intact.
    fresh = subprocess.run([*cmd[:-1], "-"], capture_output=True, check=True, timeout=30)
    require(fresh.stdout == asm.read_bytes() and fresh.stderr == log.read_bytes(),
            "changed codegen replay " + asm.name)


def trace_command(cmd):
    passes = "gisynth-joint-combiner,gisynth-amdgpu-combiner"
    return [cmd[0], "-print-before="+passes, "-print-after="+passes, *cmd[1:-1], "-"]


def check_trace(case, arm, trace, log):
    # Compare entire pinned bodies, including untouched uses and returns.
    if arm == "off":
        require(not trace and not log, "unexpected disabled pass")
        return []
    base = "joint" if case == "unstable" else case
    before = (ROOT / f"tests/codegen/{base}.before").read_text()
    if case == "unstable":
        before = before.replace("and_sub", "unstable")
    joint = ordinary = before
    if case == "joint":
        joint = ordinary = before.replace("%13:_(i64) = G_SUB", "%19:_(i64) = G_XOR").replace(
            "G_UNMERGE_VALUES %13:", "G_UNMERGE_VALUES %19:")
    if case == "xor":
        ordinary = before[:before.index("  %1:_(i32)")] + "  $vgpr0 = COPY %0:_(i32)\n" + \
                   before[before.index("  SI_RETURN"):]
    expected = ""
    changed = []
    for name, key, src, dst in [("Joint", "joint", before, joint),
                                ("AMDGPU", "amdgpu", joint, ordinary)]:
        if src != dst:
            changed.append(key)
        tag = f"GISynth{name}Combiner (gisynth-{key}-combiner) ***:\n"
        expected += "# *** IR Dump Before " + tag + src + "\n"
        expected += "# *** IR Dump After " + tag + dst + "\n"
    lines = trace.splitlines(keepends=True)
    debug = "".join(s for s in lines if s.startswith("gisel-synth"))
    bodies = "".join(s for s in lines if not s.startswith("gisel-synth"))
    require(debug == log, "different matcher trace")
    require(bodies == expected, "unexpected pass effect " + case)
    return changed


def capture_trace(cmd, asm, *, replay=False):
    fresh = subprocess.run(trace_command(cmd), capture_output=True, check=True, timeout=30)
    path = asm.with_suffix(".trace")
    require(fresh.stdout == asm.read_bytes(), "instrumentation changed assembly")
    if replay:
        require(fresh.stderr == path.read_bytes(), "changed pass trace")
    else:
        path.write_bytes(fresh.stderr)


def metrics(asm, log, case, arm):
    stderr = log.read_text()
    require("fallback" not in stderr.lower(), "unexpected fallback")
    trace = asm.with_suffix(".trace")
    changed = check_trace(case, arm, trace.read_text(), stderr)
    guards = re.findall(r"^gisel-synth: guard passed: (\w+)$", stderr, re.M)
    applied = re.findall(r"^gisel-synth-joint: applied: (\w+)$", stderr, re.M)
    text = asm.read_text()
    encodings = re.findall(r"; encoding: \[([^\]]+)\]", text)
    code = bytes(int(b,16) for e in encodings for b in e.split(","))
    stats = {}
    for key in ("codeLenInByte","TotalNumSgprs","NumVgprs","ScratchSize"):
        value, = re.findall(r"; " + key + r"[: =]+(\d+)", text)
        stats[key] = int(value)
    require(len(code) == stats["codeLenInByte"] > 0, "incomplete machine code")
    return dict(assembly=digest(asm), log=digest(log), trace=digest(trace),
                guards=guards, jointApplied=applied, changedPasses=changed,
                instructions=len(encodings), code=code.hex(), **stats)


def measure(source, arm, pair):
    prefix = RESULTS / f"{source.stem}-{pair}-{arm}"
    asm, log = prefix.with_suffix(".s"), prefix.with_suffix(".log")
    cmd = command(source, arm, asm)
    start = time.perf_counter()
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
    seconds = time.perf_counter() - start
    log.write_text(p.stderr)
    p.check_returncode()
    capture_trace(cmd, asm)
    return dict(command=cmd, seconds=seconds, pair=pair, arm=arm, source=digest(source),
                **metrics(asm, log, source.stem, arm))


def check(case, group):
    require(set(group) == set(ARMS), "missing arm")
    off, old, pilot = [group[k] for k in ARMS]
    for arm, record in group.items():
        active = arm != "off"
        require(record["guards"] == ([XOR] if active and case == "xor" else []) and
                record["jointApplied"] == ([JOINT] if active and case == "joint" else []),
                "matcher mismatch")
    require(old["code"] == pilot["code"], "changed historical result")
    if CASES[case]:
        require(pilot["codeLenInByte"] < off["codeLenInByte"] and
                pilot["instructions"] <= off["instructions"], "unprofitable pilot")
    else:
        require(pilot["code"] == off["code"], "changed negative control")


def compare(samples, confidence, seed):
    """Summarize already validated triples, pairing by repetition within each fixture."""
    metrics = ("instructions", "codeLenInByte", "TotalNumSgprs", "NumVgprs", "ScratchSize")
    observed, times, report = {}, {}, {}
    for sample in samples:
        case, runs = sample["case"], sample["runs"]
        # The output paths in the command change on every repetition.
        state = canonical({arm:{k:v for k,v in runs[arm].items()
                                if k not in ("pair","seconds","command")} for arm in ARMS})
        require(observed.setdefault(case, state) == state, "unstable compiler output " + case)
        for arm in ARMS[1:]:
            times.setdefault((case,arm), []).append(runs[arm]["seconds"] - runs["off"]["seconds"])
            delta = {k:runs[arm][k] - runs["off"][k] for k in metrics}
            report.setdefault(case, {})[arm] = dict(delta=delta)
    for (case,arm), values in times.items():
        report[case][arm]["seconds"] = dict(mean=mean(values), interval=interval(values,confidence,seed))
    return report


def run():
    RESULTS.mkdir(exist_ok=True)
    report = RESULTS / "measurements.json"
    report.unlink(missing_ok=True)
    policy = load(ROOT/"integration/policy.json")["comparison"]
    instances = check_instances(check=True)
    manifest = load(MANIFEST)
    build = digest(MANIFEST)
    require(load(OUT/"instances.json")["build"] == build and
            digest(LLC) == manifest["artifacts"][str(LLC)], "wrong pilot")
    samples = []
    rng = random.Random(policy["seeds"][0])
    for case in CASES:
        source = ROOT / f"tests/codegen/{case}.ll"
        for pair in range(policy["minimumPairs"]):
            group = {arm:measure(source,arm,pair) for arm in rng.sample(ARMS,3)}
            check(case,group)
            samples.append(dict(case=case,order=list(group),runs=group))
        print(case, "bytes", group["off"]["codeLenInByte"], "->", group["pilot"]["codeLenInByte"])
    require(digest(OUT/"instances.json") == instances and digest(MANIFEST) == build and
            digest(LLC) == manifest["artifacts"][str(LLC)], "pilot changed during measurement")
    report.write_bytes(canonical(dict(build=build,instances=instances,baseline=digest(BASELINE),samples=samples,
                                      scope="paired fixtures only",seed=policy["seeds"][0])))


if __name__ == "__main__":
    run()
