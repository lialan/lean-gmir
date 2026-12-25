"""Prepare the real pass snapshots, demonstrations and comparison commands for 29D11 and 29D13.

Run with PYTHONPATH=tests:integration:region-core/tests. The product runs separately, through segments.py capture.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

import fastmath_cases
import float_cases
import float_memory_cases
import float_pairs
import float_vector_cases
import float_verdicts
import region_fixtures
import test_float_joined
import test_region_arith


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def targets(out, *, amd_only=False):
    amd = os.environ["GMIR_TEST_FLOAT_LLC"]
    arm = None if amd_only else os.environ["LLC"]
    calls = []

    def llc(tool, text, *args):
        argv = [tool, *args, "-verify-machineinstrs", "-o", "-", "-"]
        calls.append(argv)
        return subprocess.run(argv, input=text, text=True, stdout=subprocess.PIPE, check=True).stdout

    def machine(text, step="none", tool=amd, cpu="gfx1100"):
        switches = ["-mtriple=amdgcn-amd-amdhsa", "-mcpu=" + cpu] if tool == amd else ["-mtriple=aarch64"]
        return llc(tool, text, *switches, "-x", "mir", "-run-pass=" + step)

    trip = ["%0:_(f32) = COPY $vgpr0", "%1:_(f64) = G_FPEXT %0(f32)", "%2:_(f32) = G_FPTRUNC %1(f64)", "$vgpr0 = COPY %2(f32)"]
    mad = [*(f"%{i}:_(f32) = COPY $vgpr{i}" for i in range(3)), "%3:_(f32) = G_FMAD %0, %1, %2", "$vgpr0 = COPY %3(f32)"]
    for name, step, lines in (("trip", "amdgpu-prelegalizer-combiner", trip), ("mad", "legalizer", mad), ("arm", "", None)):
        if amd_only and name == "arm":
            return
        if lines:
            source = region_fixtures.module({name: [*lines, "S_ENDPGM 0, implicit $vgpr0"]}, cpu="gfx1100")
            (out / (name + ".mir")).write_text(source)
            old, new = machine(source), machine(source, step)
            tool, reg = amd, "$vgpr0"
        else:
            source = '''target triple = "aarch64-unknown-linux-gnu"
define float @arm(float %x) {
  %a = fpext float %x to double
  %b = fptrunc double %a to float
  ret float %b
}
'''
            (out / "arm.ll").write_text(source)
            old, new = [llc(arm, source, "-global-isel", f"-stop-{when}=aarch64-prelegalizer-combiner") for when in ("before", "after")]
            tool, reg = arm, "$s0"
        if name == "mad":
            assert "G_FMAD" in old and "G_FMUL" in new and "G_FADD" in new
            wrong = new.replace("G_FADD", "G_FSUB")
        else:
            assert "G_FPTRUNC" in old and "G_FPEXT" in old and "G_FPTRUNC" not in new and "G_FPEXT" not in new
            wrong = new.replace(reg + " = COPY %0(f32)", "%9:_(f32) = G_FNEG %0\n    " + reg + " = COPY %9(f32)")
        assert wrong != new
        for text in (old, new, wrong):
            machine(text, tool=tool)
        yield name, old, new, {name: "PROVED"}
        yield name + "-wrong", old, wrong, {name: "REFUTED"}

    # The combiner folds the two least subnormals as gradual inputs, even with an input flush mode.
    folded = test_float_joined.folded
    raw = float_pairs.snapshots({"reading": (folded("G_FADD", 1, 1), folded("", 2), None, "ieee|preservesign")})[0]
    kept = machine(raw, "amdgpu-prelegalizer-combiner", cpu="gfx1250")
    assert "G_FADD" not in kept and "G_FCONSTANT float 2.802600e-45" in kept
    machine(kept, cpu="gfx1250")
    (out / "reading.input.mir").write_text(raw)
    (out / "reading.fold.mir").write_text(kept)
    (out / "compiler.json").write_text(json.dumps(dict(commands=calls, binaries={t: sha(Path(t)) for t in (amd, arm)}), indent=1))


def demonstrations():
    fast = fastmath_cases.CASES
    cases = {"fuse_witness": fast["fuse_witness"], "fuse_witness_without": fast["fuse_witness_without"],
             "add_plus_zero_f32": test_region_arith.CASES["add_plus_zero_f32"], "trip_f16": float_cases.build()["trip_f16"]}
    yield "scalar", *float_verdicts.modules(cases), {n: x[3] for n, x in cases.items()}
    joined = {"add_zero_lane_two": float_vector_cases.CHOICES["add_zero_lane_two"],
              "fuse_load_f32_f16": float_memory_cases.CHOICES["fuse_load_f32_f16"]}
    yield "joined", *float_pairs.snapshots(joined), {"add_zero_lane_two": "REFUTED", "fuse_load_f32_f16": "PROVED"}


def prepare(out, corpus, baseline):
    out.mkdir(parents=True, exist_ok=True)
    jobs, expected = {}, {}

    def pair(name, before, after):
        jobs[name] = dict(argv=[".lake/build/bin/gmir", "diff", str(before), str(after), "--forward", "--output", "{out}"])
        jobs[name + ".replay"] = dict(argv=[".lake/build/bin/gmir", "replay", "--evidence", "{out:" + name + "}", "--strict"], after=name)

    for name, old, new, want in [*targets(out), *demonstrations()]:
        paths = [out / f"{name}.{side}.mir" for side in ("before", "after")]
        for path, text in zip(paths, (old, new)):
            if name in ("scalar", "joined"):
                assert not (error := float_verdicts.illegal(text)), error
            path.write_text(text)
        pair(name, *paths)
        expected[name] = want
    frozen = json.loads(Path(__file__).with_name("targets.json").read_bytes())
    assert expected == frozen["expected"]
    assert json.loads((out / "compiler.json").read_bytes())["binaries"] == frozen["binaries"]
    for file, digest in frozen["files"].items():
        assert sha(out / file) == digest, file
    names = {p.parent.name for p in corpus.glob("*/before.mir") if p.with_name("after.mir").is_file()}
    assert names == {p.parent.name for p in baseline.glob("*/report.json")} and len(names) == 81
    for name in sorted(names):
        pair(name, corpus / name / "before.mir", corpus / name / "after.mir")
    (out / "expected.json").write_text(json.dumps(expected, indent=1))
    (out / "commands.json").write_text(json.dumps(jobs, indent=1))


if __name__ == "__main__":
    prepare(*map(Path, sys.argv[1:]))
