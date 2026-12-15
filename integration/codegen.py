"""Paired final-code controls for the two AMDGPU experiments."""
import random
import re
import subprocess
import time

from applications import BASELINE, LLC, OUT, ROOT, digest
from catalog import JOINT, XOR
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


def metrics(asm, log):
    stderr = log.read_text()
    require("fallback" not in stderr.lower(), "unexpected fallback")
    fired = re.findall(r"(?:gisel-synth: guard passed: |gisel-synth-joint: applied: )(\w+)", stderr)
    text = asm.read_text()
    encodings = re.findall(r"; encoding: \[([^\]]+)\]", text)
    code = bytes(int(b,16) for e in encodings for b in e.split(","))
    stats = {}
    for key in ("codeLenInByte","TotalNumSgprs","NumVgprs","ScratchSize"):
        value, = re.findall(r"; " + key + r"[: =]+(\d+)", text)
        stats[key] = int(value)
    require(len(code) == stats["codeLenInByte"] > 0, "incomplete machine code")
    return dict(assembly=digest(asm), log=digest(log), fired=fired,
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
    return dict(command=cmd, seconds=seconds, pair=pair, arm=arm, source=digest(source),
                **metrics(asm, log))


def check(case, group):
    require(set(group) == set(ARMS), "missing arm")
    off, old, pilot = [group[k] for k in ARMS]
    require(not off["fired"] and old["fired"] == pilot["fired"] == CASES[case], "firing mismatch")
    require(old["code"] == pilot["code"], "changed historical result")
    if CASES[case]:
        require(pilot["codeLenInByte"] < off["codeLenInByte"] and
                pilot["instructions"] <= off["instructions"], "unprofitable pilot")
    else:
        require(pilot["code"] == off["code"], "changed negative control")


def run():
    RESULTS.mkdir(exist_ok=True)
    report = RESULTS / "measurements.json"
    report.unlink(missing_ok=True)
    policy = load(ROOT/"integration/policy.json")["comparison"]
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
    report.write_bytes(canonical(dict(build=build,baseline=digest(BASELINE),samples=samples,
                                      scope="paired fixtures only",seed=policy["seeds"][0])))


if __name__ == "__main__":
    run()
