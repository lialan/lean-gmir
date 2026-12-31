"""Real pass outputs and the pairs of the demonstrations for test_float_release.py. tests/data/float-targets.json has their digests."""
import hashlib
import os
import subprocess

import fastmath_cases
import float_cases
import float_memory_cases
import float_pairs
import float_vector_cases
import float_verdicts
import region_fixtures
import test_region_arith


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def targets(out):
    amd = os.environ["GMIR_TEST_FLOAT_LLC"]

    def machine(text, step="none"):
        argv = [amd, "-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx1100", "-x", "mir", "-run-pass=" + step,
                "-verify-machineinstrs", "-o", "-", "-"]
        return subprocess.run(argv, input=text, text=True, stdout=subprocess.PIPE, check=True).stdout

    trip = ["%0:_(f32) = COPY $vgpr0", "%1:_(f64) = G_FPEXT %0(f32)", "%2:_(f32) = G_FPTRUNC %1(f64)", "$vgpr0 = COPY %2(f32)"]
    mad = [*(f"%{i}:_(f32) = COPY $vgpr{i}" for i in range(3)), "%3:_(f32) = G_FMAD %0, %1, %2", "$vgpr0 = COPY %3(f32)"]
    for name, step, lines in (("trip", "amdgpu-prelegalizer-combiner", trip), ("mad", "legalizer", mad)):
        source = region_fixtures.module({name: [*lines, "S_ENDPGM 0, implicit $vgpr0"]}, cpu="gfx1100")
        (out / (name + ".mir")).write_text(source)
        old, new = machine(source), machine(source, step)
        if name == "mad":
            assert "G_FMAD" in old and "G_FMUL" in new and "G_FADD" in new
            wrong = new.replace("G_FADD", "G_FSUB")
        else:
            assert "G_FPTRUNC" in old and "G_FPEXT" in old and "G_FPTRUNC" not in new and "G_FPEXT" not in new
            wrong = new.replace("$vgpr0 = COPY %0(f32)", "%9:_(f32) = G_FNEG %0\n    $vgpr0 = COPY %9(f32)")
        assert wrong != new
        for text in (old, new, wrong):
            machine(text)
        yield name, old, new, {name: "PROVED"}
        yield name + "-wrong", old, wrong, {name: "REFUTED"}


def demonstrations():
    fast = fastmath_cases.CASES
    cases = {"fuse_witness": fast["fuse_witness"], "fuse_witness_without": fast["fuse_witness_without"],
             "add_plus_zero_f32": test_region_arith.CASES["add_plus_zero_f32"], "trip_f16": float_cases.build()["trip_f16"]}
    yield "scalar", *float_verdicts.modules(cases), {n: x[3] for n, x in cases.items()}
    joined = {"add_zero_lane_two": float_vector_cases.CHOICES["add_zero_lane_two"],
              "fuse_load_f32_f16": float_memory_cases.CHOICES["fuse_load_f32_f16"]}
    yield "joined", *float_pairs.snapshots(joined), {"add_zero_lane_two": "REFUTED", "fuse_load_f32_f16": "PROVED"}
